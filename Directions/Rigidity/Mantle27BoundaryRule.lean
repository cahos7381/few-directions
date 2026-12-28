module

public import Directions.Rigidity.Mantle27Boundary

/-!
# The local real normal comparison from the submean property
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {u v : Ω → ℝ} {F φ : ℝ → ℝ} {K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

open Metric
variable {U E : Set ℝ} {D : ℝ → ℝ → ℝ} {s t q ε a b x r R : ℝ}

theorem ramp_integrable (h : r < R) (s : ℝ) : Integrable (ramp s r R) := by
  have hi : IntegrableOn (ramp s r R) (closedBall s R) :=
    (ramp_continuous _ _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply ((integrable_indicator_iff measurableSet_closedBall).mpr hi).congr
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ closedBall s R
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,ramp_outer h hx]

omit [IsFiniteMeasure μ] in
theorem Sweep.proxy_nonneg (hs : Sweep ρ u v) (hr : r < R) (ht : 0 < t)
    (he : 0 ≤ ε) (hl : ∀ x : ℝ, ∀ h ∈ Ioc (0:ℝ) t, -ε ≤ D x h)
    (hd : ∀ x ∈ E, ∀ h ∈ Ioc (0:ℝ) t, q ≤ D x h)
    (hm : ∀ᵐ x : ℝ, x ∈ closedBall s R →
      Integrable (fun w => normalPair μ F D x t (u w) (v w)) ρ ∧
      0 ≤ ∫ w, normalPair μ F D x t (u w) (v w) ∂ρ)
    (hi : Integrable (proxy u v μ F (ramp s r R) E q t ε) (ρ.prod volume)) :
    0 ≤ ∫ p, proxy u v μ F (ramp s r R) E q t ε p ∂ρ.prod volume := by
  rw [integral_prod_symm _ hi]
  apply integral_nonneg_of_ae
  filter_upwards [hm,(integrable_prod_iff' hi.aestronglyMeasurable).mp hi |>.1] with x hx hj
  by_cases he' : x ∈ closedBall s R
  · obtain ⟨hi',hn⟩ := hx he'
    apply le_trans _ (integral_mono_ae (hi'.const_mul (ramp s r R x)) hj ?_)
    · rw [integral_const_mul]
      exact mul_nonneg (ramp_nonneg hr s x) hn
    exact hs.vertical.mono fun w hw => proxy_upper μ u v F (ramp_test hr s) ht he hl hd w hw x
  simp [proxy,movedTrace,movedMean,movedMass,travel,ramp_outer hr he']

theorem BoundaryMean.rule (hm : BoundaryMean ρ u v μ F U D)
    (hs : Sweep ρ u v) (hu : volume U ≠ ⊤) (hf : Measurable F) (hi : Integrable F) :
    SweepRule ρ u v μ F U D := by
  intro E q T he hsub _ hT hd s hsu r R hr hR hball
  obtain ⟨e,he₀,h₁⟩ := hm.error
  have hE := ne_top_of_le_ne_top hu (measure_mono hsub)
  apply hs.proxy_estimate he hE (ramp_test hR s) (ramp_integrable hR s) hf hi he₀
  filter_upwards [self_mem_nhdsWithin,h₁,hm.mean s hsu R (hr.trans hR) hball,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT)] with t ht he' hb ht'
  have h₂ : ∀ x ∈ E, ∀ h ∈ Ioc (0:ℝ) t, q ≤ D x h :=
    fun x hx h hh => hd x hx h ⟨hh.1,hh.2.trans_lt ht'⟩
  exact hs.proxy_nonneg hR ht he'.1 he'.2 h₂ hb
    (hs.proxy_int μ he hE (ramp_test hR s) (ramp_integrable hR s) hf hi q _ ht)

theorem BoundaryMean.select (hm : BoundaryMean ρ u v μ F U D)
    (hs : Sweep ρ u v) (hu : IsOpen U) (hb : volume U ≠ ⊤)
    (hf : Measurable F) (hi : Integrable F) {T : ℝ} (hT : 0 < T)
    (hd : ∀ h ∈ Ioo (0:ℝ) T, Measurable (fun s => D s h))
    (hc : ∀ s ∈ U, ContinuousOn (D s) (Ioo 0 T)) :
    ∀ᵐ s : ℝ, s ∈ U → ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
      ∀ n, 0 < h n ∧ D s (h n) < (μ.rnDeriv volume s).toReal + 1/((n:ℝ)+1) :=
  LevelControl.sequence (SweepRule.level (hm.rule hs hb hf hi) hs hb hf hi) hu hT hd hc

end Directions.Mantle
