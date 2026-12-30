module

public import Addenda.Configurations.EraseReduction

/-!
# Every even residue has the claimed number of distinct keys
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

def correct (h : ℕ) := (candidates h).dedup.length = number h ∧
  (candidates h).all (fun k => decide (k ≤ 29)) = true ∧
  (ready h 2 = true → residual h 2 = 0)

instance (h : ℕ) : Decidable (correct h) := by unfold correct;infer_instance

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem finite_check : (List.range 36).all (fun i =>
    (List.range 35).all fun j => decide (correct (2*(35*i+j)))) = true := by
  decide +kernel

theorem valid_keys (hv : Even h) : correct h := by
  have hf : correct (h%2520) := by
    let n := (h%2520)/2
    have hi : n/35 < 36 := by unfold n;omega
    have ht := List.all_eq_true.mp finite_check _ (List.mem_range.mpr hi)
    have hh := of_decide_eq_true (List.all_eq_true.mp ht _ (List.mem_range.mpr (Nat.mod_lt n (by decide))))
    rw [Nat.even_iff] at hv
    rwa [show 2*(35*(n/35)+n%35) = h%2520 by unfold n;omega] at hh
  unfold correct at hf ⊢
  simp only [candidates_mod,number_mod,residual_mod (show 2 ∈ exceptional by decide),ready,
    Nat.dvd_mod_iff (by decide : 2 ∣ 2520),Nat.dvd_mod_iff (by decide : 2*2 ∣ 2520)] at hf ⊢
  exact hf

end Deletion
end Triple

end Trace

end Directions
