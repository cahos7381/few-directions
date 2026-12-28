module

public import Directions.Reduction.BandGapAngularView

/-!
# The pair direction law is diffuse and dominated by the same direction measure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem pair_measurable : Measurable (fun e : ℂ × ℂ => code (e.2-e.1)) :=
  code_measurable.comp (measurable_snd.sub measurable_fst)

theorem pair_probability [IsProbabilityMeasure μ] : IsProbabilityMeasure (pairAngles μ) := by
  refine ⟨?_⟩
  rw [pairAngles, Measure.map_apply pair_measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem pair_integral [IsFiniteMeasure μ] {A : Set ℂ} (ha : MeasurableSet A) :
    pairAngles μ A = ∫⁻ p, visible μ p A ∂μ := by
  rw [pairAngles, Measure.map_apply pair_measurable ha, Measure.prod_apply (pair_measurable ha)]
  exact lintegral_congr_ae (Eventually.of_forall fun p =>
    (Measure.map_apply (μ := μ) (visible_measurable p) ha).symm)

theorem pair_dominated [IsProbabilityMeasure μ]
    (h : ∀ p ∈ live μ, visible μ p ≤ Λ) : pairAngles μ ≤ Λ := by
  refine Measure.le_iff.mpr fun A ha => ?_
  rw [pair_integral ha]
  refine le_trans (b := ∫⁻ _ : ℂ, Λ A ∂μ) (lintegral_mono_ae ?_) ?_
  · exact (live_ae μ).mono fun p hp => h p hp A
  rw [lintegral_const, measure_univ, mul_one]

theorem visible_diffuse (h : ∀ p d, μ (rayLine p d) = 0) (p : ℂ) :
    NullSingletonClass (visible μ p) := by
  refine ⟨fun d => ?_⟩
  rw [visible, Measure.map_apply (visible_measurable p) (measurableSet_singleton d)]
  refine measure_mono_null ?_ (h p d)
  intro q hq
  change code (q-p) = d at hq
  change q-p = d * conj (q-p)
  rw [← hq, code_cancel]

theorem pair_diffuse [IsFiniteMeasure μ] (h : ∀ p d, μ (rayLine p d) = 0) :
    NullSingletonClass (pairAngles μ) := by
  refine ⟨fun d => ?_⟩
  rw [pair_integral (measurableSet_singleton d)]
  have hz (p : ℂ) : visible μ p {d} = 0 := (visible_diffuse h p).measure_singleton _
  simp_rw [hz, lintegral_zero]

end BandGap

end Directions
