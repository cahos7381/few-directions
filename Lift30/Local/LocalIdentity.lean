module

public import Lift30.Local.LocalScale

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From the two-parameter limit identity to a power law

This is equation (11) in the conjugates manuscript. The time window
carrying finite nonzero mass may be on either half-axis. The input is
a single almost-everywhere equality for the product measure, with no
exceptional set fixed ahead of time.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

variable {Z E : Type*} [MeasurableSpace Z]

theorem ae_fiber {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {P : (ℝ × ℝ) × X → Prop}
    (h : ∀ᵐ z ∂(((volume : Measure ℝ).prod volume).prod ν), P z) :
    ∀ᵐ r : ℝ, ∀ᵐ q ∂ν, ∀ᵐ s : ℝ, P ((r,s),q) := by
  have ha := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) ν
  have hh := (MeasurePreserving.symm _ ha).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with r hr
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hr)

theorem signed_observable {N : Z → ℝ} {L : ℝ → Measure Z}
    (hN : Measurable N) (hm : ∀ s, MeasurableSet s → Measurable (fun t => L t s))
    (hb : ∀ t, L t univ ≤ 1) (hn : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0) :
    ∃ e : ℝ, MeasurePreserving (fun t => e*t) volume volume ∧
      ObservableLaw N (fun t => L (e*t)) := by
  by_cases h : ∀ᵐ t : ℝ, 0 < t → L t {z | 0 < N z} = 0
  · have hp : MeasurePreserving (fun t : ℝ => -1*t) volume volume := by
      simp only [neg_one_mul]
      exact Measure.measurePreserving_neg (volume : Measure ℝ)
    refine ⟨-1,hp,hN,fun s hs => (hm s hs).comp hp.measurable,fun t => hb _,?_⟩
    intro h'
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]
      simp
    apply hn
    filter_upwards [h,hp.quasiMeasurePreserving.ae h',hne] with t ht ht' ht₀
    rcases ht₀.lt_or_gt with hlt|hlt
    · simp only [neg_one_mul,neg_neg] at ht'
      exact ht' (neg_pos.mpr hlt)
    exact ht hlt
  refine ⟨1,?_,?_⟩
  · simp only [one_mul]
    exact MeasurePreserving.id (volume : Measure ℝ)
  simpa only [one_mul] using (show ObservableLaw N L from ⟨hN,hm,hb,h⟩)

variable [MetricSpace E] [MeasurableSpace E]
    {μ : Measure (ℝ × E)} {N : Z → ℝ} {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}
    {D : E → E → Z → Z}

structure PairIdentity (μ : Measure (ℝ × E)) (N : Z → ℝ) (D : E → E → Z → Z)
    (L : ℝ → Measure Z) (M : ℝ → ℝ → Measure Z) : Prop where
  norm : Measurable N
  eval : ∀ s, MeasurableSet s → Measurable (fun t => L t s)
  mass : ∀ t, L t univ ≤ 1
  live : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0
  dilation : ∀ V W, V ≠ W → Measurable (D V W)
  scale : ∀ V W, V ≠ W → ∀ z, N (D V W z) = dist V W*N z
  identity : ∀ᵐ z ∂(((volume : Measure ℝ).prod volume).prod (μ.prod μ)),
    z.2.1.1 < z.2.2.1 → z.2.1.2 ≠ z.2.2.2 →
    M z.1.1 z.1.2 = (L ((z.1.2-z.1.1)/(z.2.2.1-z.2.1.1))).map (D z.2.1.2 z.2.2.2)

theorem PairIdentity.power [SFinite μ] (h : PairIdentity μ N D L M)
    (hne : ∀ᵐ q ∂(μ.prod μ), q.1.2 ≠ q.2.2) : ∃ c p : ℝ, 0 < c ∧ PairPower μ c p := by
  obtain ⟨e,he,hL⟩ := signed_observable h.norm h.eval h.mass h.live
  obtain ⟨r,hr⟩ := (ae_fiber h.identity).exists
  have hp := (measurePreserving_add_left volume r).comp he
  apply hL.pairs (M := fun t => M r (r+e*t))
  filter_upwards [hr,hne] with q hq hq'
  intro hlt
  refine ⟨hq',D q.1.2 q.2.2,h.dilation _ _ hq',h.scale _ _ hq',?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hq] with t ht
  intro _
  specialize ht hlt hq'
  change M r (r+e*t) = (L ((r+e*t-r)/(q.2.1-q.1.1))).map (D q.1.2 q.2.2) at ht
  rwa [add_sub_cancel_left,mul_div_assoc] at ht

theorem PairIdentity.power_of_diffuse [SFinite μ] [MeasurableEq E]
    (h : PairIdentity μ N D L M) (hy : ∀ y : E, ∀ᵐ q ∂μ, q.2 ≠ y) :
    ∃ c p : ℝ, 0 < c ∧ PairPower μ c p :=
  h.power (ae_unequal_second hy)

theorem PairIdentity.not_ultrametric [ProperSpace E] [MeasurableEq E] [IsProbabilityMeasure μ]
    (h : PairIdentity μ N D L M) (hx : AtomlessAxis μ) (hy : ∀ y : E, ∀ᵐ q ∂μ, q.2 ≠ y)
    (hu : ∀ a b d : E, dist a d ≤ max (dist a b) (dist b d)) : False := by
  obtain ⟨c,p,hc,hp⟩ := h.power_of_diffuse hy
  exact no_ultrametric_pairs hp hc hx hu

end Directions.BandGap.Lift
