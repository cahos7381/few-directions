module

public import Directions.Margin.OpenAngle28Compact

/-!
# Comparing all limiting observer fans without a small-ball estimate
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.OpenAngle28

open BandGap Wiring Wiring.Sectors Trace Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {B c : ℝ}
variable {γ : Measure ℝ} {p : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

variable [IsProbabilityMeasure μ]

theorem fade_le (hg : ∀ i, General (Q i)) (hn : ∀ i, (Q i).Nonempty)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (he : EmpiricalLimit Q μ) (hl : DirectionLimit Q Λ)
    (hp : Accumulates Q p) (hf : UnitTest f) (n : ℕ) :
    (∫ q, sightTest f n p q ∂μ) ≤ ∫ d, f d ∂Λ := by
  by_contra! hlt
  let I := fun z => ∫ q, sightTest f n z q ∂μ
  let J := ∫ d, f d ∂Λ
  let ε := (I p - J)/4
  change J < I p at hlt
  have hε : 0 < ε := by unfold ε; linarith
  have hi : Continuous I := integral_sight_cont hf n
  obtain ⟨r,hr,hcont⟩ := Metric.continuousAt_iff.mp (hi.continuousAt (x:=p)) ε hε
  have hu := Tint.uniform hn hb he (isCompact_closedBall p r) (sight_cont hf n) hε
  have hd := (hl f hf.1).eventually_lt_const (show J < J+ε by linarith)
  obtain ⟨i,⟨z,hz,hz'⟩,hi,hj⟩ := ((hp r hr).and_eventually (hu.and hd)).exists
  have h₁ := hcont hz'
  rw [Real.dist_eq] at h₁
  have h₂ := hi z (Metric.mem_closedBall.mpr hz'.le)
  change |Frost.average _ _ _ - I z| < ε at h₂
  have h₃ := fan_sum (hg i) hz hf n
  have heq : 4*ε = I p-J := by unfold ε; ring
  linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).1]

theorem visible_le [NullSingletonClass μ] [IsFiniteMeasure Λ]
    (hg : ∀ i, General (Q i)) (hn : ∀ i, (Q i).Nonempty)
    (hb : ∀ i, ∀ p ∈ Q i, ‖p‖ ≤ B)
    (he : EmpiricalLimit Q μ) (hl : DirectionLimit Q Λ)
    (hp : Accumulates Q p) : visible μ p ≤ Λ := by
  have := visible_probability (μ:=μ) p
  refine tests_dominate (fun g hg' => ?_)
  exact le_of_tendsto (fade_remove hg' p)
    (Eventually.of_forall (fade_le hg hn hb he hl hp hg'))

theorem diffuse_chart [IsFiniteMeasure Λ] [NullSingletonClass μ]
    (hu : ∀ᵐ d ∂Λ, ‖d‖=1) (h : ∀ p d, μ (rayLine p d)=0) :
    NullSingletonClass (activeSlopes μ Λ) := by
  have := active_diffuse (Λ:=Λ) h
  have he : (activeSlopes μ Λ).map wrap = active μ Λ := by
    rw [activeSlopes,Measure.map_map wrap_measurable chart_measurable]
    suffices wrap ∘ chart =ᵐ[active μ Λ] id by rw [Measure.map_congr this,Measure.map_id]
    filter_upwards [active_unit (μ:=μ) hu,(active μ Λ).ae_ne (-1)] with d hd hne
    exact wrap_chart hd hne
  refine ⟨fun v => ?_⟩
  have hv : active μ Λ {wrap v}=0 := measure_singleton _
  rw [← he,Measure.map_apply wrap_measurable (measurableSet_singleton _)] at hv
  exact measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_singleton (wrap v))) hv

end Directions.OpenAngle28
