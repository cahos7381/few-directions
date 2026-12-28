module

public import Directions.Reduction.PlexEstimate

/-!
# Complex inverse-cube moments with arbitrary test polynomials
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

theorem test (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (h : 2*deficit P + F.natDegree + 1 < P.card) :
    ∑ x ∈ P, F.eval (project t x) / (jac P t x)^3 = 0 := by
  have hd : (fiber t Q * F).natDegree < P.card - 1 := by
    apply natDegree_mul_le.trans_lt
    have hw := width hq t
    omega
  have hd' : (fiber t Q * F).degree < (P.card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show (fiber t Q * F).natDegree < P.card by omega)
  have hi := Lagrange.coeff_eq_sum (s:=P) (v:=project t) (injective ht).injOn hd'
  rw [coeff_eq_zero_of_natDegree_lt hd] at hi
  apply mul_left_cancel₀ (show numerator P t ≠ 0 from pow_ne_zero _ (ray_ne P ht))
  rw [mul_sum,mul_zero,hi]
  apply sum_congr rfl
  intro x hx
  rw [eval_mul,fiber_at hp hq hx ht]
  change _ = numerator P t / jac P t x ^ 2 * _ / jac P t x
  ring

theorem inverse_cube (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*(lines P).card+3 < 3*P.card) :
    ∑ x ∈ P, 1 / (jac P t x)^3 = 0 := by
  have h := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at h
  simpa only [eval_one] using test (F:=1) hp hq ht (by simp;omega)

theorem roots (hp : Regular P) (hq : Table P Q) (ht : t.im ≠ 0)
    (hs : 2*(lines P).card+3+A.card < 3*P.card) :
    ∑ x ∈ P \ A, gapsAt A t (project t x) / (jac P t x)^3 = 0 := by
  have h := Jet.count hp (by omega)
  rw [Turn.slope_count hp] at h
  let F := Lagrange.nodal A (project t)
  have hn : F.natDegree = A.card := Lagrange.natDegree_nodal
  have hi := test (F:=F) hp hq ht (by omega)
  simp only [F,Lagrange.eval_nodal] at hi
  unfold gapsAt
  rw [← hi]
  apply sum_subset sdiff_subset
  intro x hx ha
  have hh : x ∈ A := by_contra (fun e => ha (mem_sdiff.mpr ⟨hx,e⟩))
  rw [prod_eq_zero (f:=fun y => project t x-project t y) hh (sub_self _),zero_div]

end Plex

end Directions
