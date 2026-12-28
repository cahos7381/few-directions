module

public import Directions.Occupancy.SweepCrossings

/-!
# Sign tests for a sum of two square roots
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sweep

open scoped Classical

variable {x y a b c u v w r s : ℝ} {i j m n : ℕ}

open Polynomial

variable {P Q S T U V : ℝ[X]}

theorem deg_sq (h : P.natDegree ≤ i) : (P^2).natDegree ≤ 2*i :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left _ h)

theorem deg_times (h : P.natDegree ≤ i) (g : Q.natDegree ≤ j) :
    (P*Q).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add h g)

theorem deg_minus (h : P.natDegree ≤ i) (g : Q.natDegree ≤ i) :
    (P-Q).natDegree ≤ i := (natDegree_sub_le ..).trans (max_le h g)

theorem deg_plus (h : P.natDegree ≤ i) (g : Q.natDegree ≤ i) :
    (P+Q).natDegree ≤ i := (natDegree_add_le ..).trans (max_le h g)

def oneRad (P Q S : ℝ[X]) (x : ℝ) := P.eval x + Q.eval x * Real.sqrt (S.eval x)

theorem one_guard (hp : P.natDegree ≤ i) (hq : Q.natDegree ≤ j) (hs : S.natDegree ≤ 2) :
    Guard (i+j+max (2*i) (2*j+2)) (fun x y =>
      Consistent S x y → 0 ≤ S.eval x → Same (oneRad P Q S x) (oneRad P Q S y)) := by
  have hd : (P^2-Q^2*S).natDegree ≤ max (2*i) (2*j+2) :=
    (natDegree_sub_le ..).trans (max_le_max (deg_sq hp) (deg_times (deg_sq hq) hs))
  refine (((poly_guard P hp).and (poly_guard Q hq)).and
    (poly_guard (P^2-Q^2*S) hd)).imp le_rfl ?_
  rintro x y ⟨⟨ha,hb⟩,hc⟩ h₁ h₂
  exact Same.surd ha hb h₁ h₂ (by simpa only [Consistent,eval_sub,eval_pow,eval_mul] using hc)

def twoRad (P Q S T U : ℝ[X]) (x : ℝ) :=
  oneRad P Q S x + T.eval x * Real.sqrt (U.eval x)

theorem two_guard (hp : P.natDegree ≤ 3) (hq : Q.natDegree ≤ 1) (hs : S.natDegree ≤ 2)
    (ht : T.natDegree ≤ 1) (hu : U.natDegree ≤ 2) :
    Guard 33 (fun x y => Consistent S x y → Consistent U x y → 0 ≤ S.eval x → 0 ≤ U.eval x →
      Same (twoRad P Q S T U x) (twoRad P Q S T U y)) := by
  let A := P^2 + Q^2*S - T^2*U
  let B := C (2:ℝ)*P*Q
  have ha : A.natDegree ≤ 6 := deg_minus (deg_plus (deg_sq hp)
    ((deg_times (deg_sq hq) hs).trans (by decide))) ((deg_times (deg_sq ht) hu).trans (by decide))
  have hb : B.natDegree ≤ 4 := deg_times (deg_times (show (C (2:ℝ)).natDegree ≤ 0 by simp) hp) hq
  have h (x : ℝ) (hx : 0 ≤ S.eval x) :
      (oneRad P Q S x)^2-(T.eval x)^2*U.eval x = oneRad A B S x := by
    simp only [A,B,oneRad,eval_sub,eval_add,eval_mul,eval_C,eval_pow]
    linear_combination (Q.eval x)^2 * Real.sq_sqrt hx
  refine (((one_guard hp hq hs).and (poly_guard T ht)).and (one_guard ha hb hs)).imp
    (by decide) ?_
  rintro x y ⟨⟨h₁,h₂⟩,h₃⟩ hx hy hx' hy'
  exact Same.surd (h₁ hx hx') h₂ hy hy' (by
    rw [h x hx',h y (Same.nonneg hx |>.mp hx')]
    exact h₃ hx hx')

end Sweep

end Directions
