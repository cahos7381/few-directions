module

public import Lift30.Local.LocalRelative
/-!
# Conditional pair identity for a moving projective chart

No stationarity or tightness of the unscaled clock increments appears
in this theorem. Only their relative changes must tend to zero in
window density along the selected sequence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {μ : Measure (ℝ × F)} [IsProbabilityMeasure μ] {r : CrossingRow} {q : r.Schedule}
    {V : ℤ → F} {N : ℕ → ℕ} {c : ℕ → ℝ × F} {H : Z → ℝ}
    {D : ℕ → ℝ} {η : E → Z} {pole : Z} {Y S : ℤ → E} {d : F → F → Z → Z}

theorem ClockAnnulus.identity_of_relative (ha : ClockAnnulus atTop N D S)
    (hc : DenseRange c) (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1) (hd : Tendsto D atTop atTop)
    (hη : Continuous η) (hlim : Tendsto η (cocompact E) (𝓝 pole))
    (hH : Measurable H) (hu : IsOpen {z | 0 < H z}) (hp : ∀ x : E, x ≠ 0 → 0 < H (η x))
    (hY : ∀ R, MeanTight atTop N R (stepSize Y)) (hS : RelativeClock atTop N S)
    (hrow : CenteredMarks c μ atTop N (r.point V))
    (hcell : CenteredCells c (cellIntensity μ) atTop N (q.cellMarks V) q.occupied)
    (hdrift : r.MeanDrift atTop N)
    (hlink : ∀ n, ∀ p : ℤ × ℤ, p.1 ≠ p.2 → differenceSample η D Y n p =
      d (V p.1) (V p.2) (clockSample η D S n (r.label p.1 p.2)))
    (hx : AtomlessAxis μ) (hv : ∀ y : F, ∀ᵐ p ∂μ, p.2 ≠ y)
    (hD : Measurable (fun p : (F × F) × Z => d p.1.1 p.1.2 p.2))
    (hcont : ∀ V W, V ≠ W → ∀ z : Z,
      ContinuousAt (fun p : (F × F) × Z => d p.1.1 p.1.2 p.2) ((V,W),z))
    (hscale : ∀ V W, V ≠ W → ∀ z, H (d V W z) = dist V W*H z) :
    ∃ (L : ℝ → Measure Z) (M : ℝ → ℝ → Measure Z),
      PairIdentity μ H d L M ∧ (∀ t, L t univ = 1) ∧
      EvalMeasurable (Function.uncurry M) ∧ (∀ x y, M x y univ = 1) := by
  have : Nonempty Z := ⟨η 0⟩
  obtain ⟨s,L,M,hs,hL,hl,hM,hm,hclock,hpair⟩ := common_weak_subsequence ht hn
    (clockSample η D S) (fun n i j => differenceSample η D Y n (i,j))
  have hst := hs.tendsto_atTop
  have ht' := ht.comp hst
  have hd' := hd.comp hst
  have hgrid := hclock.grid ht' hL (fun t => (hl t).le)
  have hlive := (ha.comp hst).live ht' hd' hη hu hp hclock
  have hr := (hrow.comp hst).hats ht' hd' (hη.uniformContinuous_of_tendsto_cocompact hlim)
    (fun R => (hY R).comp hst)
  have hq := (hcell.comp hst).relative_hats ht' (D ∘ s) hη hlim (hS.comp hst) q.occupied_bound
  have hrl := q.rankLimits_of_hats (M := Function.curry M)
    (Y := differenceSample η (D ∘ s) Y) (S := clockSample η (D ∘ s) S)
    hc ht' hspeed hL (fun t => (hl t).le) hM (fun x y => (hm (x,y)).le) hpair hgrid hr hq
  refine ⟨L,Function.curry M,?_,hl,hM,fun x y => hm (x,y)⟩
  exact identity_of_rankLimits hx hv hH hL (fun t => (hl t).le) hlive hM
    (fun x y => (hm (x,y)).le) hD hcont hscale hrl
    (q.match_tests (hdrift.comp hst) ht' (fun n => hn (s n)) (fun n => hlink (s n)))

end Directions.BandGap.Lift
