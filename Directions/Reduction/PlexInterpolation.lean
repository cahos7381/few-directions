module

public import Directions.Reduction.PlexComplex

/-!
# Lagrange recovery on any sufficiently large subset of samples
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

theorem basis (S : Finset ℂ) (t x z : ℂ) :
    (Lagrange.basis S (project t) x).eval z = gapsAt (S.erase x) t z / jac S t x := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,
    eval_X,prod_mul_distrib,prod_inv_distrib,gapsAt,jac]
  rw [div_eq_mul_inv,mul_comm]

theorem degree (hq : Table P Q) (hs : 2*deficit P < S.card) (t : ℂ) :
    (fiber t Q).degree < (S.card : WithBot ℕ) :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast ((width hq t).trans_lt hs))

theorem restricted (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hsp : S ⊆ P) (hs : 2*deficit P < S.card) (z : ℂ) :
    (fiber t Q).eval z =
      numerator P t * ∑ x ∈ S,
        gapsAt (S.erase x) t z / ((jac P t x)^2 * jac S t x) := by
  have h := Lagrange.eq_interpolate ((injective ht).injOn) (degree hq hs t)
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [eval_mul,eval_C,basis,fiber_at hp hq (hsp hx) ht]
  ring

theorem recovery (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*deficit P < P.card) (z : ℂ) :
    (fiber t Q).eval z =
      numerator P t * ∑ x ∈ P, gapsAt (P.erase x) t z / (jac P t x)^3 := by
  rw [restricted hp hq ht (Subset.refl P) hs z]
  simp only [pow_succ _ 2]

theorem gaps_eq (hx : x ∈ P) (t z : ℂ) :
    gapsAt P t z = (z-project t x) * gapsAt (P.erase x) t z :=
  (mul_prod_erase P (fun y => z-project t y) hx).symm

theorem fraction (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*deficit P < P.card) (hz : gapsAt P t z ≠ 0) :
    (fiber t Q).eval z / gapsAt P t z =
      numerator P t * ∑ x ∈ P, 1 / ((jac P t x)^3 * (z-project t x)) := by
  rw [recovery hp hq ht hs z,mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [gaps_eq hx] at hz ⊢
  field_simp [right_ne_zero_of_mul hz]

end Plex

end Directions
