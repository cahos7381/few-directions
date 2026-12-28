module

public import Directions.Reduction.PlexInterpolation

/-!
# Finite bounds at samples and an arbitrary evaluation point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Plex

open scoped Classical
open Wiring Jet Polynomial Vista
variable {P S A T : Finset ℂ} {x y z p q a b t v : ℂ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℂ[X]} {Q R : ℝ[X][X]}

theorem maximal (f : ℂ → ℂ) (h : P.Nonempty) :
    ∃ x ∈ P, ‖∑ y ∈ P, f y‖ ≤ (P.card:ℝ) * ‖f x‖ := by
  obtain ⟨x,hx,hh⟩ := exists_max_image P (fun y => ‖f y‖) h
  refine ⟨x,hx,?_⟩
  have ha : ‖∑ y ∈ P, f y‖ ≤ ∑ _ ∈ P, ‖f x‖ :=
    (norm_sum_le _ _).trans (sum_le_sum hh)
  simpa only [sum_const,nsmul_eq_mul] using ha

theorem exact_value (hp : Regular P) (hq : Table P Q) (hx : x ∈ P) (ht : t.im ≠ 0) :
    ‖(fiber t Q).eval (project t x)‖ * ‖jac P t x‖^2 = ‖(Vista.rays P).eval t‖^2 := by
  rw [fiber_at hp hq hx ht,numerator,norm_div,norm_pow,norm_pow]
  exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (jac_ne ht _ _)))

theorem upper (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*deficit P < P.card) (z : ℂ) :
    ∃ x ∈ P, ‖(fiber t Q).eval z‖ * ‖jac P t x‖^3 ≤
      (P.card:ℝ)*‖(Vista.rays P).eval t‖^2 * ‖gapsAt (P.erase x) t z‖ := by
  obtain ⟨x,hx,h⟩ := maximal (P:=P)
    (fun y => gapsAt (P.erase y) t z / (jac P t y)^3) (card_pos.mp (by omega))
  refine ⟨x,hx,?_⟩
  rw [recovery hp hq ht hs z,numerator,norm_mul,norm_pow]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity))
  have hn : ‖jac P t x‖ ≠ 0 := norm_ne_zero_iff.mpr (jac_ne ht _ _)
  rw [norm_div,norm_pow]
  apply le_of_eq
  field_simp

theorem quotient_upper (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*deficit P < P.card) (hz : gapsAt P t z ≠ 0) :
    ∃ x ∈ P, ‖(fiber t Q).eval z / gapsAt P t z‖ * ‖jac P t x‖^3 * ‖z-project t x‖ ≤
      (P.card:ℝ)*‖(Vista.rays P).eval t‖^2 := by
  obtain ⟨x,hx,h⟩ := upper hp hq ht hs z
  refine ⟨x,hx,?_⟩
  rw [gaps_eq hx] at hz ⊢
  rw [norm_div,norm_mul]
  have h₁ := norm_pos_iff.mpr (left_ne_zero_of_mul hz)
  have h₂ := norm_pos_iff.mpr (right_ne_zero_of_mul hz)
  field_simp
  linarith only [h]

end Plex

end Directions
