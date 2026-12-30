module

public import Addenda.Counting.CensusMinor

/-!
# One or two counts account for all but a sharp linear number of classes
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

def majority (n : ℕ) :=
  if 3 ∣ n-1 then shapes n (decode (n-1) 5) ∪ shapes n (decode (n-1) 9)
  else shapes n (decode (n-1) 1)

def minority (n : ℕ) := population n \ majority n

theorem majority_sub (n : ℕ) : majority n ⊆ population n := by
  have hs (m : ℕ) : shapes n m ⊆ population n := Set.subset_iUnion _ m
  unfold majority
  split
  · exact Set.union_subset (hs _) (hs _)
  exact hs _

theorem bucket (hn : 55002 ≤ n) (ho : Odd n) (hk : k ≤ 29) :
    2*((shapes n (decode (n-1) k)).ncard : ℤ) =
      (factor (n-1) : ℤ)*(base (n-1) k + correction (n-1) k) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  rw [exact_list hn ho,Set.ncard_coe_finset]
  exact final_count (by omega) hv hk

theorem bucket_finite (hn : 55002 ≤ n) (ho : Odd n) (m : ℕ) : (shapes n m).Finite := by
  rw [exact_list hn ho]
  exact Finset.finite_toSet _

theorem leading (hn : 55002 ≤ n) (ho : Odd n) :
    2*((majority n).ncard : ℤ) =
      (factor (n-1) : ℤ)*(↑((n-1)/2) + if 3 ∣ n-1 then correction (n-1) 5 +
        correction (n-1) 9 else correction (n-1) 1) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  unfold majority
  by_cases ht : 3 ∣ n-1
  · have hd : decode (n-1) 5 ≠ decode (n-1) 9 :=
      fun he => (by decide : (5:ℕ) ≠ 9) ((decoded (by omega) (by decide) (by decide)).mp he)
    rw [ite_eq_left ht,ite_eq_left ht,Set.ncard_union_eq (incompatible hd)
      (bucket_finite hn ho _) (bucket_finite hn ho _),Nat.cast_add,mul_add,
      bucket hn ho (by decide),bucket hn ho (by decide),←mul_add]
    congr 1
    have he : base (n-1) 5 + base (n-1) 9 = (n-1)/2 := by
      simp only [base,ite_eq_left ht,ite_true,show (9:ℕ) ≠ 5 by decide,ite_false]
      rw [Nat.even_iff] at hv
      omega
    omega
  simp only [ite_eq_right ht,bucket hn ho (by decide : 1 ≤ 29)]
  simp [base,ht]


theorem total (hn : 55002 ≤ n) (ho : Odd n) :
    (population n).Finite ∧ (population n).ncard = factor (n-1) * ((n-1+2)/4) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  rw [all_shapes hn ho,Set.ncard_coe_finset,count_full hv (by omega)]
  exact ⟨finite_toSet _,rfl⟩

theorem remainder_count (hn : 55002 ≤ n) (ho : Odd n) :
    (minority n).ncard = factor (n-1) * perRadius (n-1) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  obtain ⟨hf,ht⟩ := total hn ho
  have he := Set.ncard_sdiff_add_ncard_of_subset (majority_sub n) hf
  rw [ht,←show minority n = population n \ majority n by rfl] at he
  have hc : (2:ℤ)*↑(minority n).ncard + 2*↑(majority n).ncard =
      (factor (n-1) : ℤ)*(2*↑((n-1+2)/4)) := by
    rw [←mul_add,←Nat.cast_add,he,Nat.cast_mul]
    ring
  rw [leading hn ho,scale_total hv,←adjust_rate hv,mul_add,mul_add] at hc
  have hr : (2:ℤ)*↑(minority n).ncard = 2*(↑(factor (n-1))*↑(perRadius (n-1))) := by
    linear_combination hc
  exact_mod_cast mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) hr

theorem sharp (hn : 55002 ≤ n) (ho : Odd n) :
    (minority n).ncard ≤ factor (n-1) * 14 ∧
    ((minority n).ncard = factor (n-1) * 14 ↔ n%1260 = 631) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  have hp : 0 < factor (n-1) := by unfold factor;split <;> omega
  rw [remainder_count hn ho,Nat.mul_right_inj hp.ne',(sharp_rate hv).2]
  exact ⟨Nat.mul_le_mul_left _ (sharp_rate hv).1,by omega⟩

end Census
end Deletion
end Triple

end Trace

end Directions
