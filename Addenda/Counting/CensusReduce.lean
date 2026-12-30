module

public import Addenda.Counting.CensusAdjust

/-!
# The correction depends only on a divisor of 2520
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

namespace Census
variable {r s l' : ℕ} {P Q : Finset ℂ} {D : Set (Finset ℂ)}

theorem divisor (hd : d ∣ 2520) : d ∣ h.gcd 2520 ↔ d ∣ h := by
  rw [Nat.dvd_gcd_iff,and_iff_left hd]

theorem small_gcd (h : ℕ) : small (h.gcd 2520) = small h := by
  unfold small
  congr 1
  apply List.filter_congr
  intro e he
  simp only [ready,divisor (factors he).2.1,divisor (factors he).2.2.1]

theorem fee_gcd (h e : ℕ) (hd : d ∣ 2520) :
    localFee (h.gcd 2520) e d = localFee h e d := by
  rw [localFee,Nat.gcd_assoc,Nat.gcd_eq_right hd,localFee]

theorem same_deposit (he : e ∈ exceptional) (h k : ℕ) :
    difference (h.gcd 2520) k e = difference h k e := by
  simp only [difference,deposit,usual,key,residual,divisor (by decide : 3 ∣ 2520),
    fee_gcd h e (by decide : 60 ∣ 2520),fee_gcd h e (by decide : 42 ∣ 2520)]
  by_cases ht : 3 ∣ h
  · have ht' := (divisor (by decide : 3 ∣ 2520)).mpr ht
    simp only [hasSpin,Nat.dvd_div_iff_mul_dvd ht',Nat.dvd_div_iff_mul_dvd ht,divisor (factors he).2.2.2]
  simp only [ite_eq_right ht]

theorem correction_gcd (h k : ℕ) : correction (h.gcd 2520) k = correction h k := by
  have ht : h.gcd 2520 % 4 = 2 ↔ h%4=2 := by
    have h₂ := divisor (h := h) (by decide : 2 ∣ 2520)
    have h₄ := divisor (h := h) (by decide : 4 ∣ 2520)
    omega
  simp only [correction,small_gcd,fixedFee,ht]
  rw [sum_congr rfl (fun e he => same_deposit (mem_small.mp he).1 h k)]

end Census
end Deletion
end Triple

end Trace

end Directions
