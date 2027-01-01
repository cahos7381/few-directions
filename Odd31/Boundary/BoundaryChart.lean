/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.AffineBoundary
public import Critical31.Geometry.CriticalModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace Boundary

open Complex
variable {p q u v w : ℂ} {A : Finset ℝ} {r s k m K : ℕ} {t : ℝ}

/-- One-dimensional growth estimate for the affine chart. -/
def Growth (r K : ℕ) : Prop :=
  ∀ {A : Finset ℝ} {S : Finset ℂ}, 1 ∈ S → (∀ z∈S, z.re ≠ 0) →
    (∀ z∈S, Near A (r*S.card) (fun x => z.re*x+z.im)) →
    ¬Collinear ℝ (S : Set ℂ) → (∃ z∈S, z.re ≠ 1 ∧ z.re ≠ -1) →
    A.card ≤ K*S.card

def base (P : Finset ℂ) := (P.filter (fun z => z.im = 0)).image Complex.re
def off (P : Finset ℂ) := P.filter (fun z => z.im ≠ 0)
def dual (z : ℂ) : ℂ := ⟨z.im⁻¹,-z.re/z.im⟩
def params (P : Finset ℂ) := (off P).image dual

theorem mem_base : t ∈ base P ↔ (t:ℂ) ∈ P := by
  constructor
  · intro ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    rwa [show (z.re:ℂ)=z by apply Complex.ext <;> simp [he]]
  intro ht
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,ofReal_im _⟩,rfl⟩

theorem base_card (P : Finset ℂ) :
    (base P).card = (P.filter fun z => z.im = 0).card := by
  apply card_image_iff.mpr
  intro x hx y hy he
  exact Complex.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem params_card (P : Finset ℂ) : (params P).card = (off P).card := by
  apply card_image_iff.mpr
  intro x hx y _ he
  have hi := inv_injective (show x.im⁻¹=y.im⁻¹ from congrArg Complex.re he)
  have hr : -x.re/x.im = -y.re/y.im := congrArg Complex.im he
  rw [←hi] at hr
  exact Complex.ext (neg_injective ((div_left_inj₀ (mem_filter.mp hx).2).mp hr)) hi

theorem sizes (P : Finset ℂ) : (base P).card + (params P).card = P.card := by
  rw [base_card,params_card]
  exact card_filter_add_card_filter_not _

theorem unit_param (hI : I ∈ P) : 1 ∈ params P := by
  exact mem_image.mpr ⟨I,mem_filter.mpr ⟨hI,one_ne_zero⟩,by apply Complex.ext <;> simp [dual]⟩

theorem nonzero (hz : z∈params P) : z.re ≠ 0 := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact inv_ne_zero (mem_filter.mp hw).2

theorem to_angles (hz : z ∈ params P) :
    (base P).image (fun x => z.re*x+z.im) ⊆ (angles P).image Neg.neg := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,hn⟩ := mem_filter.mp hw
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨_,mem_angles.mpr ⟨w,hw,(a:ℂ),mem_base.mp ha,hn,rfl⟩,?_⟩
  simp only [dual,angle,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
  ring

theorem near_map (hI : I ∈ P) (hc : (angles P).card ≤ (base P).card + m)
    (hz : z ∈ params P) : Near (base P) m (fun x => z.re*x+z.im) := by
  have hn := nonzero hz
  refine ⟨fun _ _ he => mul_left_cancel₀ hn (add_right_cancel he),?_⟩
  have hh : base P ⊆ (angles P).image Neg.neg := by
    simpa using to_angles (unit_param hI)
  have hu := card_le_card (sdiff_subset_sdiff (to_angles hz) (Subset.refl (base P)))
  rw [card_sdiff_of_subset hh,card_image_of_injective _ neg_injective] at hu
  omega


end Boundary


end Directions.Critical
