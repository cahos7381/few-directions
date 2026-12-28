module

public import Directions.NearMinimum.CompleteObsUnion

/-!
# Sharp integer rounding for the number of exceptional orbits
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def bins (d k D : ℕ) := d*(D-1)/k
def margin (Q d D s : ℕ) := 2*d*(2*target Q D+3) +
  2*target Q D*(s+d*(2*target Q D)*(6*D))

theorem unscale {u : ℕ} (hq : 0<Q) (hd : d ≤ Q)
    (h : 2*Q*u ≤ 2*Q*D*n+n+6*Q) :
    2*d*u ≤ 2*d*D*n+n+6*d := by
  apply Nat.le_of_mul_le_mul_left _ hq
  linarith only [Nat.mul_le_mul_left d h,Nat.mul_le_mul_right n hd]

theorem gap (hk : 0<k) (hd : d ≤ Q) :
    bins d k D+1 ≤ target Q D ∧ d*(D-1)+1 ≤ (bins d k D+1)*k := by
  refine ⟨Nat.succ_le_succ ((Nat.div_le_self ..).trans (Nat.mul_le_mul hd
    (Nat.sub_le ..))),?_⟩
  exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (d*(D-1)/k))

theorem stop (hq : 0<Q) (hd : d ≤ Q) (hD : 0<D)
    (hn : margin Q d D s < n) (ht : t ≤ target Q D) (hk : d*(D-1)+1 ≤ t*k)
    (hx : n ≤ m+2*target Q D) (hr : k*n ≤ d*r+s)
    (hj : r ≤ j + 2*target Q D*(6*D))
    (hc : 2*Q*(m+t*j) ≤ 2*Q*D*n+n+6*Q) : False := by
  have he := unscale hq hd hc
  have ha : d*D+1 ≤ d+t*k := by
    have h : d*(D-1)+d=d*D := by
      calc
        _ = d*(D-1+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hD]
    omega
  have hb : k*n ≤ d*j+(s+d*(2*target Q D)*(6*D)) := by
    linarith only [hr,Nat.mul_le_mul_left d hj]
  unfold margin at hn
  linarith only [he,Nat.mul_le_mul_right n ha,Nat.mul_le_mul_left d hx,
    Nat.mul_le_mul_left t hb,Nat.mul_le_mul_right (s+d*(2*target Q D)*(6*D)) ht,hn]

end CompleteViews

end Directions
