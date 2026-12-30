module

public import Lift30.Local.LocalMarked
/-!
# From two unmarked weak limits and the ordered intensity to the pair identity

All probability inputs above the two unmarked limits are countable
families of centered tests and tightness of two increment sequences.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {μ : Measure (ℝ × F)} [IsProbabilityMeasure μ] {r : CrossingRow} {V : ℤ → F}
    {l : Filter ι} [l.NeBot] {N : ι → ℕ} {c : ℕ → ℝ × F}
    {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z} {H : Z → ℝ}
    {D : ι → ℝ} {η : E → Z} {Y S : ℤ → E} {d : F → F → Z → Z}

theorem CrossingRow.Schedule.identity (q : r.Schedule)
    (hc : DenseRange c) (ht : Tendsto N l atTop) (hn : ∀ n, 0 < N n)
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1)
    (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hy : GridLimit l N (fun n i j => differenceSample η D Y n (i,j)) (Function.uncurry M))
    (hs : GridLimit l N (fun n _ j => clockSample η D S n j) (fun p => L p.2))
    (hd : Tendsto D l atTop) (hη : UniformContinuous η)
    (hY : ∀ R, MeanTight l N R (stepSize Y)) (hS : ∀ R, MeanTight l N R (stepSize S))
    (hrow : CenteredMarks c μ l N (r.point V))
    (hcell : CenteredCells c (cellIntensity μ) l N (q.cellMarks V) q.occupied)
    (hdrift : r.MeanDrift l N)
    (hlink : ∀ n, ∀ p : ℤ × ℤ, p.1 ≠ p.2 → differenceSample η D Y n p =
      d (V p.1) (V p.2) (clockSample η D S n (r.label p.1 p.2)))
    (hx : AtomlessAxis μ) (hv : ∀ y : F, ∀ᵐ p ∂μ, p.2 ≠ y)
    (hH : Measurable H) (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < H z} = 0)
    (hD : Measurable (fun p : (F × F) × Z => d p.1.1 p.1.2 p.2))
    (hcont : ∀ V W, V ≠ W → ∀ z : Z,
      ContinuousAt (fun p : (F × F) × Z => d p.1.1 p.1.2 p.2) ((V,W),z))
    (hscale : ∀ V W, V ≠ W → ∀ z, H (d V W z) = dist V W*H z) :
    PairIdentity μ H d L M :=
  identity_of_rankLimits hx hv hH hL hl hlive hM hm hD hcont hscale
    (q.rankLimits hc ht hspeed hL hl hM hm hy hs hd hη hY hS hrow hcell)
    (q.match_tests hdrift ht hn hlink)

end Directions.BandGap.Lift
