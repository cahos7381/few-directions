module

public import Directions.Reduction.BandGapAngularPair

/-!
# Extending almost-everywhere visibility domination to every support point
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

theorem live_closed_test {g : ℂ → ℝ} {b : ℝ} (hp : p ∈ live μ)
    (hg : Continuous g) (ha : ∀ᵐ z ∂μ, g z ≤ b) : g p ≤ b := by
  by_contra! h
  have hu : {z | b < g z} ∈ 𝓝 p := (isOpen_lt continuous_const hg).mem_nhds h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
  have hz : μ {z | b < g z} = 0 := by
    rw [ae_iff] at ha
    simpa only [not_le] using ha
  exact (hp r hr).ne' (measure_mono_null hs hz)

theorem sight_integral_le [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hv : visible μ p ≤ ν) (hf : UnitTest f) (n : ℕ) :
    (∫ q, sightTest f n p q ∂μ) ≤ ∫ d, f d ∂ν := by
  have hi : Integrable f ν := Integrable.of_bound hf.1.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hf.2 z).1]; exact (hf.2 z).2)
  refine le_trans ?_ (integral_mono_measure hv
    (Eventually.of_forall fun z => (hf.2 z).1) hi)
  rw [visible, integral_map (visible_measurable p).aemeasurable hf.1.aestronglyMeasurable]
  have hleft := Integrable.of_bound (μ := μ)
    (sight_cont_right hf n p).aestronglyMeasurable 1 (Eventually.of_forall (sight_norm hf n p))
  have hright : Integrable (fun q => f (code (q-p))) μ :=
    Integrable.of_bound (hf.1.measurable.comp (visible_measurable p)).aestronglyMeasurable
      1 (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hf.2 _).1]; exact (hf.2 _).2)
  exact integral_mono hleft hright (fun z => (sight_bounds hf n p z).2.2)

theorem visible_extend [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsFiniteMeasure ν]
    (h : ∀ᵐ z ∂μ, visible μ z ≤ ν) (hp : p ∈ live μ) : visible μ p ≤ ν := by
  have := visible_probability (μ := μ) p
  refine tests_dominate fun f hf => le_of_tendsto (fade_remove hf p) ?_
  exact Eventually.of_forall fun n => live_closed_test hp (integral_sight_cont hf n)
    (h.mono fun z hz => sight_integral_le hz hf n)

end BandGap

end Directions
