module

public import Directions.NearMinimum.RidgeRowsWide

/-!
# Real additive and multiplicative parameters have at most two periods
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

theorem square_real : SquareBound ℝˣ := by
  intro S d h
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  have hs : S ⊆ {u, -u} := by
    intro v hv
    have he : (v : ℝ)^2 = (u : ℝ)^2 := by
      rw [pow_two,pow_two]
      exact congrArg Units.val ((h v hv).trans (h u hu).symm)
    rw [mem_insert,mem_singleton]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp Units.ext (fun he' => Units.ext he')
  exact (card_le_card hs).trans card_le_two

theorem square_add : SquareBound (Multiplicative ℝ) := by
  intro S d h
  have hs : S ⊆ {Multiplicative.ofAdd (d.toAdd/2)} := by
    intro u hu
    have he := congrArg Multiplicative.toAdd (h u hu)
    rw [mem_singleton]
    apply Multiplicative.toAdd.injective
    change u.toAdd+u.toAdd=d.toAdd at he
    change u.toAdd=d.toAdd/2
    linarith
  exact (card_le_card hs).trans (by simp)

theorem periods_real {S : Finset ℝˣ} (hs : IsFiniteSubgroup S) : S.card ≤ 2 := by
  obtain ⟨u,hu,he⟩ := S.exists_max_image (fun a => |(a:ℝ)|) hs.nonempty
  have hl (a) (ha : a ∈ S) : |(a:ℝ)|≤1 := by
    have hh : |(a:ℝ)| * |(u:ℝ)| ≤ |(u:ℝ)| := by
      rw [←abs_mul]
      exact he _ (hs.mul_mem ha hu)
    exact le_of_mul_le_mul_right (by rw [one_mul];exact hh) (abs_pos.mpr u.ne_zero)
  apply square_real S 1
  intro a ha
  have h₁ := hl _ (hs.inv_mem ha)
  rw [Units.val_inv_eq_inv_val,abs_inv] at h₁
  have h₂ : 1 ≤ |(a:ℝ)| := (inv_le_one₀ (abs_pos.mpr a.ne_zero)).mp h₁
  apply Units.ext
  change (a:ℝ)*(a:ℝ)=1
  rw [←sq,←sq_abs,le_antisymm (hl _ ha) h₂,one_pow]

theorem periods_add {S : Finset (Multiplicative ℝ)} (hs : IsFiniteSubgroup S) : S.card ≤ 2 := by
  obtain ⟨u,hu,he⟩ := S.exists_max_image Multiplicative.toAdd hs.nonempty
  have hl (a) (ha : a ∈ S) : a.toAdd ≤ 0 := by
    have hh : a.toAdd+u.toAdd ≤ u.toAdd := he _ (hs.mul_mem ha hu)
    linarith
  apply square_add S 1
  intro a ha
  apply Multiplicative.toAdd.injective
  have h₁ := hl _ ha
  have h₂ : -a.toAdd ≤ 0 := hl _ (hs.inv_mem ha)
  change a.toAdd+a.toAdd=0
  linarith

end Board

end CompleteViews

end Directions
