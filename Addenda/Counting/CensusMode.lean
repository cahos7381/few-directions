module

public import Addenda.Counting.CensusMain

/-!
# The count at order h is the unique strict majority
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

def winner (h : ℕ) := if 3 ∣ h then 5 else 1

theorem winning (hh : 180 < h) (hv : Even h) :
    result h h = decode h (winner h) := by
  rw [←key_decode hv (outer hh).1,(outer hh).2]
  rfl

theorem margin (hh : 300 ≤ h) (hv : Even h) :
    (↑((h+2)/4) : ℤ) < base h (winner h) + correction h (winner h) := by
  have hs : divisors.all (fun d => decide
      ((-22:ℤ) ≤ entry (row d) 5 ∧ (-1:ℤ) ≤ entry (row d) 1)) = true := by decide +kernel
  have hl := of_decide_eq_true (List.all_eq_true.mp hs _ (on_list hv))
  unfold winner
  split
  next ht =>
    rw [table hv (by decide),base,ite_eq_left ht,ite_eq_left rfl]
    omega
  next ht =>
    rw [table hv (by decide),base,ite_eq_right ht,ite_eq_left rfl]
    omega

theorem more_than_half (hn : 55002 ≤ n) (ho : Odd n) :
    (population n).ncard < 2*(shapes n (result (n-1) (n-1))).ncard := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  have hp : 0 < factor (n-1) := by unfold factor;split <;> omega
  have hk : winner (n-1) ≤ 29 := by unfold winner;split <;> decide
  have hl := mul_lt_mul_of_pos_left (margin (by omega) hv) (show (0 : ℤ) < factor (n-1) by omega)
  rw [←bucket hn ho hk] at hl
  rw [winning (by omega) hv,(total hn ho).2]
  exact_mod_cast hl

theorem unique (hn : 55002 ≤ n) (ho : Odd n) :
    (population n).ncard < 2*(shapes n m).ncard ↔ m = result (n-1) (n-1) := by
  refine ⟨fun h => ?_,fun he => he ▸ more_than_half hn ho⟩
  by_contra hne
  have hs : shapes n m ∪ shapes n (result (n-1) (n-1)) ⊆ population n :=
    Set.union_subset (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)
  have he := Set.ncard_le_ncard hs (total hn ho).1
  rw [Set.ncard_union_eq (incompatible hne) (bucket_finite hn ho _) (bucket_finite hn ho _)] at he
  have := more_than_half hn ho
  omega

end Census
end Deletion
end Triple

end Trace

end Directions
