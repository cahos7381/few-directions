module

public import Lift30.Local.LocalEndpoint
/-!
# A common sample for the comparison of unmarked limits

The drift uses a deterministic subsequence. The two increment fields,
the two families of centered axis tests, and the centered cell tests then
use a single sample-dependent subsequence. Every conclusion survives a
further extraction for the unmarked weak limits.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem CrossingRow.MeanDrift.comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {r : CrossingRow} {N : ι → ℕ} {s : κ → ι}
    (h : r.MeanDrift l N) (hs : Tendsto s l' l) : r.MeanDrift l' (N ∘ s) := by
  intro R
  obtain ⟨g,hg,hg',he⟩ := h R
  exact ⟨g ∘ s,fun n => hg (s n),fun n => hg' (s n),he.comp hs⟩

variable {ι E F : Type*} [NormedAddCommGroup E] [MetricSpace F] [MeasurableSpace F]

structure ComparisonSample (c : ℕ → ℝ × F) (μ : Measure (ℝ × F)) (l : Filter ι)
    (N : ι → ℕ) (r : CrossingRow) (q : r.Schedule) (V : ℤ → F) (Y S : ℤ → E) : Prop where
  drift : r.MeanDrift l N
  vertical : ∀ R, MeanTight l N R (stepSize Y)
  clock : ∀ R, MeanTight l N R (stepSize S)
  row : CenteredMarks c μ l N (r.point V)
  cell : CenteredCells c (cellIntensity μ) l N (q.cellMarks V) q.occupied

theorem ComparisonSample.comp {κ : Type*} {l : Filter ι} {l' : Filter κ}
    {c : ℕ → ℝ × F} {μ : Measure (ℝ × F)} {N : ι → ℕ} {s : κ → ι}
    {r : CrossingRow} {q : r.Schedule} {V : ℤ → F} {Y S : ℤ → E}
    (h : ComparisonSample c μ l N r q V Y S) (hs : Tendsto s l' l) :
    ComparisonSample c μ l' (N ∘ s) r q V Y S :=
  ⟨h.drift.comp hs,fun R => (h.vertical R).comp hs,fun R => (h.clock R).comp hs,
    h.row.comp hs,h.cell.comp hs⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {r : Ω → CrossingRow} {q : ∀ ω, (r ω).Schedule} {V : Ω → ℤ → F}
    {Y S : Ω → ℤ → E} {μ : Ω → Measure (ℝ × F)} {c : ℕ → ℝ × F}
    {H : ℕ → ℕ × ℕ → Ω → ℤ → ℝ}

def rowTest (r : Ω → CrossingRow) (V : Ω → ℤ → F) (μ : Ω → Measure (ℝ × F))
    (c : ℕ → ℝ × F) (n k : ℕ) (ω : Ω) (i : ℤ) : ℝ :=
  markWeight c n k ((r ω).point (V ω) i)-(∫ x, markWeight c n k x ∂μ ω)

def clockTest (μ : Ω → Measure (ℝ × F)) (c : ℕ → ℝ × F)
    (H : ℕ → ℕ × ℕ → Ω → ℤ → ℝ) (n : ℕ) (p : ℕ × ℕ) (ω : Ω) (j : ℤ) : ℝ :=
  H n p ω j - ∫ x, pairHat c n p x ∂cellIntensity (μ ω)

def cellTest (q : ∀ ω, (r ω).Schedule) (V : Ω → ℤ → F) (c : ℕ → ℝ × F)
    (H : ℕ → ℕ × ℕ → Ω → ℤ → ℝ) (n : ℕ) (p : ℕ × ℕ)
    (ω : Ω) (i j : ℤ) : ℝ :=
  (q ω).occupied i j*pairHat c n p ((q ω).cellMarks (V ω) i j)-H n p ω j

theorem comparison_sample_subsequence (hr : StationaryRow P r)
    (hy : StationarySize P (fun ω => stepSize (Y ω)))
    (hs : StationarySize P (fun ω => stepSize (S ω)))
    (hrow : ∀ n k, StationaryTest P (rowTest r V μ c n k))
    (hclock : ∀ n p, StationaryTest P (clockTest μ c H n p))
    (hcell : ∀ n p, StationaryGrid P (cellTest q V c H n p))
    (hB : ∀ᵐ ω ∂P, ∀ n p, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, |H n p ω j| ≤ B) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, 0 < N n) ∧
      ∀ᵐ ω ∂P, ∃ s : ℕ → ℕ, StrictMono s ∧
        ComparisonSample c (μ ω) atTop (N ∘ s) (r ω) (q ω) (V ω) (Y ω) (S ω) := by
  obtain ⟨N,hN,hn,hd⟩ := hr.meanDrift_subsequence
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
  refine ⟨N,hN,hn,?_⟩
  filter_upwards [hd,hB,simultaneous_sample_subsequence hA hB' hG N] with ω hdrift hb hω
  obtain ⟨s,hstrict,ha,hu,hg⟩ := hω
  refine ⟨s,hstrict,hdrift.comp hstrict.tendsto_atTop,?_,?_,?_,?_⟩
  · simpa only [B,↓reduceIte] using hu 0
  · simpa only [B,one_ne_zero,↓reduceIte] using hu 1
  · intro n k
    have he := ha (Nat.pair 0 (Nat.pair n k))
    simp only [A,Nat.unpair_pair,↓reduceIte] at he
    exact he
  rintro n ⟨k,m⟩
  obtain ⟨C,hC,hc⟩ := hb n (k,m)
  refine ⟨H n (k,m) ω,C,hC,hc,?_,?_⟩
  · have he := hg (Nat.pair n (Nat.pair k m))
    simp only [G,Nat.unpair_pair] at he
    exact he
  have he := ha (Nat.pair 1 (Nat.pair n (Nat.pair k m)))
  simp only [A,Nat.unpair_pair,one_ne_zero,↓reduceIte] at he
  exact he

end Directions.BandGap.Lift
