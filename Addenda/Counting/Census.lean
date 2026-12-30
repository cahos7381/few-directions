module

public import Addenda.Counting.CensusMode

/-!
# Distribution of the six-point statistic across affine equivalence classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Trace Trace.Triple Trace.Triple.Deletion Trace.Triple.Deletion.Census Corners
open scoped Classical

variable {n h k r : ℕ} {u : ℂ}

/-- The number of deletion sites yielding a specified six-point count. -/
theorem direction_six_marked (hu : Twin.Valid h u) (hh : 8 ≤ h) (m : ℕ) :
    ((roots h).filter (fun x => count (puncture h u x) 6 = m)).card = 2*Census.mass h m :=
  vertex_count hu hh m

/-- Radius-independent after identifying affinely equivalent deletions. -/
theorem direction_six_at_radius (a : Twin.Admissible h r) (hh : 8 ≤ h) (m : ℕ) :
    2*(classesAt h r m).card = Census.mass h m + bump h m := at_radius a hh m

/-- The entire population, for odd n under the hypotheses in Census.shapes. -/
theorem direction_six_total (hn : 55002 ≤ n) (ho : Odd n) :
    (population n).Finite ∧ (population n).ncard = factor (n-1) * ((n+1)/4) := by
  simpa only [show n-1+2=n+1 by omega] using Census.total hn ho

/-- Counts for arbitrary targets, including unachievable ones. -/
theorem direction_six_classes (hn : 55002 ≤ n) (ho : Odd n) (m : ℕ) :
    (Census.shapes n m).Finite ∧
    2*(Census.shapes n m).ncard = factor (n-1)*(Census.mass (n-1) m + bump (n-1) m) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  refine ⟨bucket_finite hn ho m,?_⟩
  rw [exact_list hn ho,Set.ncard_coe_finset,card_list hv (by omega)]

/-- A fixed-size lookup, needing only one gcd to choose a row. -/
theorem direction_six_lookup (hn : 55002 ≤ n) (ho : Odd n) (hk : k ≤ 29) :
    2*((Census.shapes n (decode (n-1) k)).ncard : ℤ) =
      (factor (n-1) : ℤ)*(Census.base (n-1) k + entry (row ((n-1).gcd 2520)) k) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  rw [bucket hn ho hk,Census.table hv hk]

/-- The unique strict majority is given by a vertex of maximal order. -/
theorem direction_six_mode (hn : 55002 ≤ n) (ho : Odd n) (m : ℕ) :
    (population n).ncard < 2*(Census.shapes n m).ncard ↔ m = Deletion.result (n-1) (n-1) :=
  Census.unique hn ho

/-- Outside the one or two leading values only linearly many classes remain. -/
theorem direction_six_rare (hn : 55002 ≤ n) (ho : Odd n) :
    (minority n).ncard = factor (n-1) * perRadius (n-1) ∧
    (minority n).ncard ≤ factor (n-1) * 14 ∧
    ((minority n).ncard = factor (n-1) * 14 ↔ n%1260 = 631) :=
  ⟨remainder_count hn ho,sharp hn ho⟩

end Directions
