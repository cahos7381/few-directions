module

public import Lift30.Local.LocalWindow

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The multiplicative distribution identity forces a power law

The mark space can be a compactified local field. An observable N
agrees with the norm on finite nonzero marks and vanishes at both
zero and infinity. Scaling multiplies this observable by a positive
constant. Neither log moments nor a lower bound on the proportion
of finite nonzero marks are required.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

theorem ae_exp_iff {P : ℝ → Prop} :
    (∀ᵐ t : ℝ, 0 < t → P t) ↔ ∀ᵐ x : ℝ, P (Real.exp x) := by
  rw [ae_iff,ae_iff]
  constructor
  · intro h
    have hd : DifferentiableOn ℝ Real.log {t : ℝ | ¬(0 < t → P t)} := by
      intro t ht
      exact (Real.differentiableAt_log (by
        intro he
        exact ht (fun hp => (hp.ne' he).elim))).differentiableWithinAt
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hd h)
    intro x hx
    exact ⟨Real.exp x,fun hp => hx (hp (Real.exp_pos x)),Real.log_exp x⟩
  intro h
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume Real.differentiable_exp.differentiableOn h)
  intro t ht
  change ¬(0 < t → P t) at ht
  push Not at ht
  exact ⟨Real.log t,by simpa only [mem_ofPred_eq,Real.exp_log ht.1] using ht.2,
    Real.exp_log ht.1⟩

variable {Z : Type*} [MeasurableSpace Z] {N : Z → ℝ} {L M : ℝ → Measure Z}

def logLaw (N : Z → ℝ) (L : ℝ → Measure Z) (t : ℝ) : Measure ℝ :=
  ((L (Real.exp t)).restrict {z | 0 < N z}).map (fun z => Real.log (N z))

structure ObservableLaw (N : Z → ℝ) (L : ℝ → Measure Z) : Prop where
  norm : Measurable N
  eval : ∀ s, MeasurableSet s → Measurable (fun t => L t s)
  mass : ∀ t, L t univ ≤ 1
  live : ¬∀ᵐ t : ℝ, 0 < t → L t {z | 0 < N z} = 0

def ScaleLaw (N : Z → ℝ) (L M : ℝ → Measure Z) (u z : ℝ) : Prop :=
  ∃ D : Z → Z, Measurable D ∧ (∀ w, N (D w) = z*N w) ∧
    ∀ᵐ t : ℝ, 0 < t → M t = (L (t/u)).map D

theorem logLaw_apply (hN : Measurable N) (t : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    logLaw N L t s =
      L (Real.exp t) ((fun z => Real.log (N z)) ⁻¹' s ∩ {z | 0 < N z}) := by
  rw [logLaw,Measure.map_apply hN.log hs,Measure.restrict_apply (hN.log hs)]

theorem logLaw_univ (hN : Measurable N) (t : ℝ) :
    logLaw N L t univ = L (Real.exp t) {z | 0 < N z} := by
  rw [logLaw_apply hN t MeasurableSet.univ,preimage_univ,univ_inter]

theorem ObservableLaw.sub (h : ObservableLaw N L) : SubLaw (logLaw N L) := by
  constructor
  · intro s hs
    simp only [logLaw_apply h.norm _ hs]
    exact (h.eval _ ((h.norm.log hs).inter (measurableSet_lt measurable_const h.norm))).comp
      Real.measurable_exp
  intro t
  rw [logLaw_univ h.norm]
  exact (measure_mono (subset_univ _)).trans (h.mass _)

theorem ObservableLaw.positive (h : ObservableLaw N L) :
    ¬∀ᵐ t : ℝ, logLaw N L t univ = 0 := by
  intro he
  apply h.live
  rw [ae_exp_iff]
  simpa only [logLaw_univ h.norm] using he

omit [MeasurableSpace Z] in
theorem shift_log_window {D : Z → Z} {z : ℝ} (hz : 0 < z)
    (hD : ∀ w, N (D w) = z*N w) (r y : ℝ) :
    (fun w => Real.log (N w)) ⁻¹' window r (y-Real.log z) ∩ {w | 0 < N w} =
      D ⁻¹' ((fun w => Real.log (N w)) ⁻¹' window r y ∩ {w | 0 < N w}) := by
  ext w
  simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hD,mul_pos_iff_of_pos_left hz]
  by_cases hw : 0 < N w
  · simp only [hw,and_true,window,mem_Icc,Real.log_mul hz.ne' hw.ne']
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [hw,and_false]

theorem ScaleLaw.translate {u z : ℝ} (h : ScaleLaw N L M u z) (hN : Measurable N)
    (hu : 0 < u) (hz : 0 < z) :
    LawTranslate (logLaw N L) (logLaw N M) (Real.log u) (Real.log z) := by
  obtain ⟨D,hd,hD,hM⟩ := h
  rw [ae_exp_iff] at hM
  unfold LawTranslate
  filter_upwards [hM] with t ht
  intro r y
  rw [logLaw_apply hN _ (window_measurable _ _),logLaw_apply hN _ (window_measurable _ _),
    Real.exp_sub,Real.exp_log hu,ht,Measure.map_apply hd
      ((hN.log (window_measurable _ _)).inter (measurableSet_lt measurable_const hN)),
    shift_log_window hz hD]

theorem ObservableLaw.power (h : ObservableLaw N L) (M : ℝ → Measure Z) :
    ∃ c p : ℝ, 0 < c ∧ ∀ u z : ℝ, 0 < u → 0 < z →
      ScaleLaw N L M u z → z = c*u^p := by
  obtain ⟨c,p,hc,hp⟩ := h.sub.power h.positive (logLaw N M)
  exact ⟨c,p,hc,fun u z hu hz ht => hp u z hu hz (ht.translate h.norm hu hz)⟩

section Pairs

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {μ : Measure (ℝ × E)} [SFinite μ]

omit [MetricSpace E] in
theorem ae_unequal_second [MeasurableEq E] (h : ∀ y : E, ∀ᵐ q ∂μ, q.2 ≠ y) :
    ∀ᵐ q ∂(μ.prod μ), q.1.2 ≠ q.2.2 := by
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)]
  suffices he : ∀ x : ℝ × E, μ (Prod.mk x ⁻¹' {q | q.1.2 = q.2.2}) = 0 by
    simp only [he,lintegral_zero]
  intro x
  have hh := ae_iff.mp (h x.2)
  simp only [not_not] at hh
  exact measure_mono_null (fun y hy => Eq.symm hy) hh

theorem ObservableLaw.pairs (h : ObservableLaw N L)
    (ht : ∀ᵐ q ∂(μ.prod μ), q.1.1 < q.2.1 → q.1.2 ≠ q.2.2 ∧
      ScaleLaw N L M (q.2.1-q.1.1) (dist q.1.2 q.2.2)) :
    ∃ c p : ℝ, 0 < c ∧ PairPower μ c p := by
  obtain ⟨c,p,hc,hp⟩ := h.power M
  have he : ∀ᵐ q ∂(μ.prod μ), q.1.1 < q.2.1 →
      dist q.1.2 q.2.2 = c * dist q.1.1 q.2.1 ^ p := by
    filter_upwards [ht] with q hq
    intro hq'
    obtain ⟨hne,hs⟩ := hq hq'
    rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hq')]
    exact hp _ _ (sub_pos.mpr hq') (dist_pos.mpr hne) hs
  have hr := Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
  refine ⟨c,p,hc,?_⟩
  unfold PairPower
  filter_upwards [he,hr] with q hq hq'
  intro hne
  rcases hne.lt_or_gt with hl|hl
  · exact hq hl
  rw [dist_comm,dist_comm q.1.1]
  exact hq' hl

end Pairs

end Directions.BandGap.Lift
