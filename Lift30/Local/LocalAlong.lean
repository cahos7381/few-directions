/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalExtract

/-!
# Simultaneous sample extraction along a prescribed sequence
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {E F : Type*} [NormedAddCommGroup E] [MetricSpace F] [MeasurableSpace F]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {r : Ω → CrossingRow} {q : ∀ ω, (r ω).Schedule} {V : Ω → ℤ → F}
    {Y S : Ω → ℤ → E} {μ : Ω → Measure (ℝ × F)} {c : ℕ → ℝ × F}
    {H : ℕ → ℕ × ℕ → Ω → ℤ → ℝ}

theorem StationaryRow.drift_on (hr : StationaryRow P r)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ ω ∂P, (r ω).MeanDrift atTop (N ∘ m) := by
  obtain ⟨m,hm,_,he⟩ := countable_error_subsequence
    (f := fun R n ω => (r ω).spatialError R (N n))
    (fun R n => hr.measurable_spatialError R (N n))
    (fun R n ω => (r ω).spatialError_nonneg _ _)
    (fun R => (hr.spatialError_mean_zero R).comp hN)
  exact ⟨m,hm,he.mono (fun _ hω => CrossingRow.meanDrift_of_spatialError hω)⟩

theorem comparison_sample_on (hr : StationaryRow P r)
    (hy : StationarySize P (fun ω => stepSize (Y ω)))
    (hs : StationarySize P (fun ω => stepSize (S ω)))
    (hrow : ∀ n k, StationaryTest P (rowTest r V μ c n k))
    (hclock : ∀ n p, StationaryTest P (clockTest μ c H n p))
    (hcell : ∀ n p, StationaryGrid P (cellTest q V c H n p))
    (hB : ∀ᵐ ω ∂P, ∀ n p, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, |H n p ω j| ≤ B)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    ∀ᵐ ω ∂P, ∃ s : ℕ → ℕ, StrictMono s ∧
      ComparisonSample c (μ ω) atTop (N ∘ s) (r ω) (q ω) (V ω) (Y ω) (S ω) := by
  obtain ⟨m,hm,hd⟩ := hr.drift_on hN
  let A (k : ℕ) := if (Nat.unpair k).1 = 0 then
      rowTest r V μ c (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2
    else clockTest μ c H (Nat.unpair (Nat.unpair k).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair k).2).2)
  let B (k : ℕ) := if k = 0 then (fun ω => stepSize (Y ω)) else (fun ω => stepSize (S ω))
  let G (k : ℕ) := cellTest q V c H (Nat.unpair k).1 (Nat.unpair (Nat.unpair k).2)
  have hA (k : ℕ) : StationaryTest P (A k) := by
    unfold A
    split
    · exact hrow _ _
    exact hclock _ _
  have hB' (k : ℕ) : StationarySize P (B k) := by
    unfold B
    split
    · exact hy
    exact hs
  have hG (k : ℕ) : StationaryGrid P (G k) := hcell _ _
  filter_upwards [hd,hB,simultaneous_sample_subsequence hA hB' hG (N ∘ m)] with ω hdrift hb hω
  obtain ⟨s,hstrict,ha,hu,hg⟩ := hω
  refine ⟨m ∘ s,hm.comp hstrict,hdrift.comp hstrict.tendsto_atTop,?_,?_,?_,?_⟩
  · simpa only [B,↓reduceIte,Function.comp_assoc] using hu 0
  · simpa only [B,one_ne_zero,↓reduceIte,Function.comp_assoc] using hu 1
  · intro n k
    have he := ha (Nat.pair 0 (Nat.pair n k))
    simp only [A,Nat.unpair_pair,↓reduceIte] at he
    exact he
  rintro n ⟨k,l⟩
  obtain ⟨C,hC,hc⟩ := hb n (k,l)
  refine ⟨H n (k,l) ω,C,hC,hc,?_,?_⟩
  · have he := hg (Nat.pair n (Nat.pair k l))
    simp only [G,Nat.unpair_pair] at he
    exact he
  have he := ha (Nat.pair 1 (Nat.pair n (Nat.pair k l)))
  simp only [A,Nat.unpair_pair,one_ne_zero,↓reduceIte] at he
  exact he

end Directions.BandGap.Lift
