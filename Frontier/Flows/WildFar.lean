/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildLevels

/-!
# Two distant witnesses in any fixed large time slice
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {x v : ℤ → ℝ}

theorem fills_far {P : ℤ → Prop} (h : Fills P) (L : ℝ) :
    ∃ i : ℤ, L < (i:ℝ) ∧ P i := by
  obtain ⟨n,hn,ht⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop L)).and (h 1 2 (by norm_num) (by norm_num))).exists
  obtain ⟨i,hi,_,hi'⟩ := ht
  rw [one_mul] at hi
  exact ⟨i,hn.trans hi,hi'⟩

theorem sites_far {z w ε : ℝ} {N : ℕ} (h : Fills (Site d x z w ε N)) {j : ℤ}
    (hj : N ≤ j.natAbs) (m r : ℤ) :
    ∃ i, m < i ∧ r < d.rank j i ∧ |x i-z| ≤ ε := by
  obtain ⟨i,hi,hx,ha⟩ :=
    fills_far h (max (m:ℝ) ((r:ℝ)+ε*|(j:ℝ)|-j*w))
  obtain ⟨hi,hi'⟩ := max_lt_iff.mp hi
  have hl := (abs_le.mp (ha j hj)).1
  refine ⟨i,by exact_mod_cast hi,?_,hx⟩
  exact_mod_cast (show (r:ℝ) < d.rank j i by linarith)

def OrderedFar (d : Matrix) (x : ℤ → ℝ) (j : ℤ) (a b ε : ℝ) : Prop :=
  ∀ m, ∃ i k, m < i ∧ i < k ∧ d.rank j i < d.rank j k ∧ |x i-a| ≤ ε ∧ |x k-b| ≤ ε

theorem Windows.ordered (h : Windows d x v) (p q : ℤ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ j : ℤ, N ≤ j.natAbs → OrderedFar d x j (x p) (x q) ε := by
  obtain ⟨M,hM,_⟩ := h p ε he
  obtain ⟨N,hN,_⟩ := h q ε he
  refine ⟨M+N,fun j hj m => ?_⟩
  obtain ⟨i,hi,_,hx⟩ := sites_far hM (j := j) (by omega) m 0
  obtain ⟨k,hk,hr,hy⟩ := sites_far hN (j := j) (by omega) i (d.rank j i)
  exact ⟨i,k,hi,hk,hr,hx,hy⟩

end Directions.BandGap.Lift.Rank.Wild
