module

public import Addenda.Incidence.QuartPool

/-!
# Finite error terms for the total and for the first offset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

theorem bounds (hn : 55002 ≤ n) (hv : Even n) :
    (pool n).Finite ∧ standard n ⊆ pool n ∧
    (n-2).choose 4 ≤ 4*(standard n).ncard + (n-2).choose 3*cost (n-2) ∧
    4*(pool n).ncard ≤ (n-2).choose 4 + 252*((n+18)^3*2^19) := by
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  obtain ⟨hs,hl⟩ := many_classes (by omega) he
  rw [Nat.sub_add_cancel (by omega)] at hs
  obtain ⟨hf,hb⟩ := upper hn hv
  obtain ⟨ht,hq⟩ := standard_mem hn
  have hx := Set.ncard_le_ncard hs ht
  rw [Set.ncard_coe_finset] at hx
  exact ⟨hf,hq,hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _),hb⟩

theorem choose_lower (hn : 5 ≤ n) : n^4 ≤ 24*(n-2).choose 4 + 20*n^3 := by
  have he := Nat.pow_sub_le_descFactorial (n-2) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show (n-2)+1-4=n-5 by omega] at he
  change (n-5)^4 ≤ 24*(n-2).choose 4 at he
  apply le_trans _ (Nat.add_le_add_right he _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  nlinarith [Nat.zero_le (k^2)]

theorem choose_upper (n : ℕ) : 24*(n-2).choose 4 ≤ n^4 := by
  have he := Nat.descFactorial_le_pow (n-2) 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  exact he.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

def constant : ℕ := 5*10^17

theorem errors (hn : 55002 ≤ n) (hv : Even n) :
    n^4 ≤ 96*(standard n).ncard + constant*n^3 ∧
    96*(pool n).ncard ≤ n^4 + constant*n^3 := by
  obtain ⟨_,_,hl,hu⟩ := bounds hn hv
  have hs : 6*(n-2).choose 3 ≤ n^3 := by
    have he := Nat.descFactorial_le_pow (n-2) 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at he
    exact he.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hd : cost (n-2) ≤ 33^3*(16*conductor) := Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)))
  have hx := Nat.mul_le_mul_left ((n-2).choose 3) hd
  have hb := Nat.pow_le_pow_left (show n+18 ≤ 2*n by omega) 3
  rw [mul_pow] at hb
  have := choose_lower (by omega : 5 ≤ n)
  have := choose_upper n
  unfold constant
  unfold conductor at hx
  omega

end Quartic

end Trace

end Directions
