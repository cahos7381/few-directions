module

public import Addenda.Counting.CensusReduce

/-!
# Fourteen rows give every correction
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

set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

def divisors : List ℕ := [2,4,6,8,10,12,14,18,20,24,28,30,36,40,42,56,60,70,72,84,90,120,126,140,168,180,210,252,280,360,420,504,630,840,1260,2520]

def row : ℕ → ℕ
  | 2 | 10 | 14 | 70 => 2
  | 6 => 6
  | 12 | 84 => 12
  | 18 => 18
  | 30 => 30
  | 36 | 252 => 36
  | 42 => 42
  | 60 | 420 => 60
  | 90 => 90
  | 126 => 126
  | 180 | 1260 => 180
  | 210 => 210
  | 630 => 630
  | _ => 4

def entry : ℕ → ℕ → ℤ
  | 2, 0 => 2
  | 2, 1 => -1
  | 6, 0 => 2
  | 6, 1 => 2
  | 6, 5 => -2
  | 6, 9 => -1
  | 12, 2 => 4
  | 12, 3 => 2
  | 12, 5 => -4
  | 12, 9 => -2
  | 18, 0 => 2
  | 18, 5 => 2
  | 18, 9 => -3
  | 30, 0 => 2
  | 30, 5 => -10
  | 30, 9 => -5
  | 30, 13 => 8
  | 30, 17 => 6
  | 36, 3 => 2
  | 36, 6 => 4
  | 36, 9 => -6
  | 42, 0 => 2
  | 42, 5 => -14
  | 42, 9 => 13
  | 60, 2 => 4
  | 60, 3 => 2
  | 60, 5 => -20
  | 60, 9 => 14
  | 90, 0 => 2
  | 90, 9 => -15
  | 90, 17 => 12
  | 90, 21 => 2
  | 126, 0 => 2
  | 126, 9 => -15
  | 126, 13 => 14
  | 180, 3 => 2
  | 180, 6 => 4
  | 180, 9 => -22
  | 180, 13 => 16
  | 210, 0 => 2
  | 210, 5 => -22
  | 210, 9 => 7
  | 210, 13 => 8
  | 210, 17 => 4
  | 210, 25 => 2
  | 630, 0 => 2
  | 630, 9 => -27
  | 630, 13 => 12
  | 630, 17 => 12
  | 630, 29 => 2
  | _, _ => 0

theorem exhaustive : ∀ j : Fin 1261, (2*j.val) ∣ 2520 → 2*j.val ∈ divisors := by
  decide +kernel

theorem on_list (hv : Even h) : h.gcd 2520 ∈ divisors := by
  have hd := Nat.gcd_dvd_right h 2520
  have hs := Nat.le_of_dvd (by decide : 0 < 2520) hd
  have ht := (divisor (by decide : 2 ∣ 2520)).mpr (even_iff_two_dvd.mp hv)
  have he : 2*(h.gcd 2520 / 2) = h.gcd 2520 := by omega
  have hh := exhaustive ⟨h.gcd 2520 / 2,by omega⟩
  dsimp at hh
  exact he ▸ hh (by rwa [he])

theorem table_check : divisors.all (fun d => (List.range 30).all (fun k =>
    decide (correction d k = entry (row d) k))) = true := by
  decide +kernel


theorem table (hv : Even h) (hk : k ≤ 29) :
    correction h k = entry (row (h.gcd 2520)) k := by
  rw [←correction_gcd h k]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table_check _ (on_list hv)) k
    (List.mem_range.mpr (by omega)))

end Census
end Deletion
end Triple

end Trace

end Directions
