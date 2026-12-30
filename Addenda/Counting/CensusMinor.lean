module

public import Addenda.Counting.CensusPopulation

/-!
# At most fourteen exceptional classes per radius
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

def extra (h : ℕ) : ℤ := if 2 ∣ h ∧ ¬4 ∣ h then 1 else 0

def rate : ℕ → ℕ
  | 2 => 1
  | 6 => 2
  | 12 => 3
  | 18 => 1
  | 30 => 8
  | 36 => 3
  | 42 => 1
  | 60 => 3
  | 90 => 8
  | 126 => 8
  | 180 => 11
  | 210 => 8
  | 630 => 14
  | _ => 0

def majorFee (d : ℕ) : ℤ := if 3 ∣ d then entry (row d) 5 + entry (row d) 9 else entry (row d) 1

theorem check_rate : divisors.all (fun d => decide
    (2*(rate (row d) : ℤ) + majorFee d = extra d ∧ rate (row d) ≤ 14 ∧
      (rate (row d) = 14 ↔ d = 630))) = true := by decide +kernel

def perRadius (h : ℕ) := rate (row (h.gcd 2520))

theorem adjust_rate (hv : Even h) : 2*(perRadius h : ℤ) +
    (if 3 ∣ h then correction h 5 + correction h 9 else correction h 1) = extra h := by
  have he := (of_decide_eq_true (List.all_eq_true.mp check_rate _ (on_list hv))).1
  simpa only [perRadius,majorFee,extra,divisor (by decide : 2 ∣ 2520),
    divisor (by decide : 3 ∣ 2520),divisor (by decide : 4 ∣ 2520),
    table hv (by decide : 5 ≤ 29),table hv (by decide : 9 ≤ 29),
    table hv (by decide : 1 ≤ 29)] using he

theorem large_gcd : h.gcd 2520 = 630 ↔ h%1260 = 630 := by
  have ha := divisor (h := h) (by decide : 630 ∣ 2520)
  have hb := divisor (h := h) (by decide : 1260 ∣ 2520)
  have hd := Nat.gcd_dvd_right h 2520
  have hm := Nat.le_of_dvd (by decide : 0 < 2520) hd
  have hn : h.gcd 2520 ≠ 1890 := by
    intro he
    rw [he] at hd
    revert hd
    decide
  omega

theorem sharp_rate (hv : Even h) : perRadius h ≤ 14 ∧ (perRadius h = 14 ↔ h%1260 = 630) := by
  rw [←large_gcd]
  exact (of_decide_eq_true (List.all_eq_true.mp check_rate _ (on_list hv))).2

theorem scale_total (hv : Even h) : (2:ℤ)*↑((h+2)/4) = ↑(h/2) + extra h := by
  rw [Nat.even_iff] at hv
  unfold extra
  split <;> omega

end Census
end Deletion
end Triple

end Trace

end Directions
