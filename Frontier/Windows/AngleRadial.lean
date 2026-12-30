/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleNear

/-!
# A distance comparison at a displaced centre
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {A₀ : ℝ}

def reach (x y : ℂ) : ℝ := |(y-x).re|

theorem reach_nonneg (x y : ℂ) : 0 ≤ reach x y := abs_nonneg _

theorem reach_symm (x y : ℂ) : reach x y = reach y x := by
  simp only [reach,Complex.sub_re,abs_sub_comm]

theorem reach_triangle (x y z : ℂ) : reach x z ≤ reach x y+reach y z := by
  unfold reach
  rw [show (z-x).re = (y-x).re+(z-y).re by simp]
  exact abs_add_le ..

def layer (P : Finset ℂ) (A : ℝ) (x y : ℂ) :=
  P.filter fun z => reach x y ≤ A*reach x z ∧ reach x z ≤ A*reach x y

def tiny (P : Finset ℂ) (A : ℝ) (x y : ℂ) :=
  P.filter fun z => A*reach x z ≤ reach x y

def wide (P : Finset ℂ) (A : ℝ) (x y : ℂ) :=
  P.filter fun z => reach x z ≤ A*reach x y

theorem reduce_center (hA : 1 ≤ A₀)
    (hu : 4*A₀*reach x u ≤ reach x y) :
    layer P A₀ x y ⊆ layer P (4*A₀) u y := by
  have h₁ := mul_le_mul_of_nonneg_right hA (reach_nonneg x u)
  have h₂ := reach_triangle x u y
  have h₃ := reach_triangle u x y
  rw [reach_symm u x] at h₃
  intro z hz
  obtain ⟨hz,h₄,h₅⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,?_,?_⟩
  · have h₆ := mul_le_mul_of_nonneg_left (reach_triangle x u z)
      (show 0 ≤ A₀ by linarith)
    linarith only [h₁,h₃,h₄,h₆,hu,reach_nonneg x y]
  have h₆ := reach_triangle u x z
  rw [reach_symm u x] at h₆
  have h₇ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A₀ by linarith)
  have h₈ := mul_le_mul_of_nonneg_right hA (reach_nonneg x y)
  linarith only [h₁,h₅,h₆,h₇,h₈,hu,reach_nonneg x y]

theorem layer_mono {B₀ : ℝ} (h : A₀ ≤ B₀) :
    layer P A₀ x y ⊆ layer P B₀ x y := by
  intro z hz
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,h₁.trans (mul_le_mul_of_nonneg_right h (reach_nonneg x z)),
    h₂.trans (mul_le_mul_of_nonneg_right h (reach_nonneg x y))⟩

theorem recover_center (hA : 1 ≤ A₀)
    (hu : u ∈ tiny P (32*A₀) x y) :
    layer P (4*A₀) u y ⊆ layer P (32*A₀) x y := by
  apply Subset.trans _ (layer_mono (show 4*(4*A₀) ≤ 32*A₀ by linarith))
  apply reduce_center (A₀:=4*A₀) (by linarith) (x:=u) (u:=x)
  rw [reach_symm u x]
  have h₁ := (mem_filter.mp hu).2
  have h₂ := mul_le_mul_of_nonneg_right hA (reach_nonneg x u)
  linarith only [h₁,h₂,reach_triangle x u y,reach_nonneg x u]

theorem layer_contains (hA : 1 ≤ A₀)
    (hu : u ∈ tiny P (32*A₀) x y) :
    layer P A₀ x y ⊆ layer P (4*A₀) u y := by
  apply reduce_center hA
  have h₁ := (mem_filter.mp hu).2
  linarith only [h₁,reach_nonneg x y]

theorem inner_cover (hA : 1 ≤ A₀) :
    wide P 1 x y ⊆ tiny P (32*A₀) x y ∪ layer P (32*A₀) x y := by
  intro z hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  by_cases hu : 32*A₀*reach x z ≤ reach x y
  · exact mem_union_left _ (mem_filter.mpr ⟨hz,hu⟩)
  have he := mul_le_mul_of_nonneg_right hA (reach_nonneg x y)
  exact mem_union_right _ (mem_filter.mpr ⟨hz,by linarith,by linarith [reach_nonneg x y]⟩)

end Directions.BandGap.Lift.Angles
