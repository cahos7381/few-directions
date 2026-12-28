module

public import Directions.Rigidity.TideTicks

/-!
# A positive compact piece with uniform decay of mass over radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff

open Filter MeasureTheory Set Metric BandGap
open scoped Classical Topology ENNReal
variable {μ ν : Measure ℂ} {K E S : Set ℂ} {n k : ℕ} {c e r R M A : ℝ} {p z : ℂ}


theorem uniform_of_ticks [IsFiniteMeasure μ]
    (h : TendstoUniformlyOn (ratio μ) (fun _ => 0) atTop S) : uniformLight μ S := by
  intro A hA
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h (A/2) (by positivity))
  refine ⟨tick n,tick_pos n,?_⟩
  intro p hp r hr hs
  obtain ⟨k,hk,h₁,h₂⟩ := tick_cover hr hs
  have h₃ := hn k hk p hp
  rw [dist_zero_left,Real.norm_eq_abs] at h₃
  have h₄ : μ.real (closedBall p (tick k)) < (A/2)*tick k :=
    (div_lt_iff₀ (tick_pos k)).mp ((le_abs_self _).trans_lt h₃)
  apply (measureReal_mono (closedBall_subset_closedBall h₁)).trans
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ hA.le]

theorem select_uniform [IsFiniteMeasure μ] (h : 0 < μ (thin μ)) :
    ∃ S : Set ℂ, MeasurableSet S ∧ 0 < μ S ∧ uniformLight μ S := by
  have ht := measure_ne_top μ (thin μ)
  obtain ⟨T,hs,hm,hb,hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun k => (ratio_measurable μ k).stronglyMeasurable)
    (stronglyMeasurable_const (b := (0:ℝ))) (thin_measurable μ) ht
    (ae_of_all μ fun _ hx => hx) (ENNReal.half_pos h.ne')
  refine ⟨thin μ \ T,(thin_measurable μ).diff hm,?_,uniform_of_ticks hu⟩
  rw [measure_sdiff hs hm.nullMeasurableSet (measure_ne_top μ T)]
  exact tsub_pos_of_lt (hb.trans_lt (ENNReal.half_lt_self h.ne' ht))

theorem trimmed [IsFiniteMeasure μ] (hs : MeasurableSet S) (hp : 0 < μ S)
    {P : ℂ → Prop} (ha : ∀ᵐ z ∂μ, P z) :
    ∃ E ⊆ S, IsCompact E ∧ 0 < μ E ∧ ∀ z ∈ E, P z := by
  let N := toMeasurable μ {z | ¬P z}
  have hn : μ N = 0 := (measure_toMeasurable _).trans (ae_iff.mp ha)
  have hx : 0 < μ (S \ N) := by rwa [measure_sdiff_null hn]
  obtain ⟨E,he,hc,hd⟩ := (hs.diff (measurableSet_toMeasurable μ _)).exists_isCompact_sdiff_lt
    (measure_ne_top μ (S \ N)) hx.ne'
  refine ⟨E,he.trans sdiff_subset,hc,?_,?_⟩
  · apply pos_iff_ne_zero.mpr
    intro hz
    rw [measure_sdiff_null hz] at hd
    exact lt_irrefl _ hd
  intro z hz
  by_contra h
  exact (he hz).2 (subset_toMeasurable μ _ (show z ∈ {w | ¬P w} from h))

end Wolff

end Directions
