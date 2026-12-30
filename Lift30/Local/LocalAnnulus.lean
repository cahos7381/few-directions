module

public import Lift30.Local.LocalLive
/-!
# From an annulus of clock marks to the conditional pair identity

No limit kernels are assumed. A single comparison sample and annulus
data suffice for the compact extraction and both decouplings.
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
    {D : ℕ → ℝ} {η : E → Z} {Y S : ℤ → E} {d : F → F → Z → Z}

theorem ComparisonSample.identity_of_annulus
    (h : ComparisonSample c μ atTop N r q V Y S)
    (hc : DenseRange c) (ht : Tendsto N atTop atTop) (hn : ∀ n, 0 < N n)
    (hspeed : ∀ᵐ p ∂μ, |p.1| ≤ 1)
    (ha : ClockAnnulus atTop N D S) (hd : Tendsto D atTop atTop)
    (hη : UniformContinuous η) (hH : Measurable H) (hu : IsOpen {z | 0 < H z})
    (hp : ∀ x : E, x ≠ 0 → 0 < H (η x))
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
  have hv' := hs.tendsto_atTop
  have h' := h.comp hv'
  have ht' := ht.comp hv'
  have hd' := hd.comp hv'
  have hgrid := hclock.grid ht' hL (fun t => (hl t).le)
  have hlive := (ha.comp hv').live ht' hd' hη.continuous hu hp hclock
  refine ⟨L,Function.curry M,?_,hl,hM,fun x y => hm (x,y)⟩
  exact q.identity hc ht' (fun n => hn (s n)) hspeed hL (fun t => (hl t).le)
    hM (fun x y => (hm (x,y)).le) hpair hgrid hd' hη h'.vertical h'.clock
    h'.row h'.cell h'.drift (fun n => hlink (s n)) hx hv hH hlive hD hcont hscale

end Directions.BandGap.Lift
