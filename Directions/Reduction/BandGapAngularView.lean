module

public import Directions.Reduction.BandGapAngularCompare

/-!
# Every accumulation point sees a submeasure of the direction law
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

theorem visible_measurable (p : ℂ) : Measurable (fun q => code (q-p)) :=
  code_measurable.comp (measurable_id.sub measurable_const)

theorem visible_probability [IsProbabilityMeasure μ] (p : ℂ) :
    IsProbabilityMeasure (visible μ p) := by
  refine ⟨?_⟩
  rw [visible, Measure.map_apply (visible_measurable p) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem fade_remove [IsFiniteMeasure μ] [NullSingletonClass μ] (hf : UnitTest f) (p : ℂ) :
    Tendsto (fun n => ∫ q, sightTest f n p q ∂μ) atTop (𝓝 (∫ d, f d ∂visible μ p)) := by
  rw [visible, integral_map (visible_measurable p).aemeasurable hf.1.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (sight_cont_right hf n p).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (sight_norm hf n p)) ?_
  filter_upwards [μ.ae_ne p] with q hq
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_const
    (norm_pos_iff.mpr (sub_ne_zero.mpr hq))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  rw [sightTest, fade, min_eq_left hn, one_mul]

theorem visible_bound [IsProbabilityMeasure μ] [NullSingletonClass μ] {B : ℝ}
    (h : Frost.Cloud atTop Q Q μ C α B) (hg : ∀ i, General (Q i))
    (hl : DirectionLaw Q Λ) (hp : Accumulates Q p) : visible μ p ≤ Λ := by
  have := visible_probability (μ := μ) p
  have := hl.finite
  refine tests_dominate (fun f hf => ?_)
  exact le_of_tendsto (fade_remove hf p)
    (Eventually.of_forall (fade_compare h hg hl.weak hp hf))

theorem visible_live [IsProbabilityMeasure μ] [NullSingletonClass μ] {B : ℝ}
    (h : Frost.Cloud atTop Q Q μ C α B) (hg : ∀ i, General (Q i))
    (hn : ∀ i, (Q i).Nonempty) (he : EmpiricalLimit Q μ)
    (hl : DirectionLaw Q Λ) (hp : p ∈ live μ) : visible μ p ≤ Λ :=
  visible_bound h hg hl (live_accumulates hn he hp)

end BandGap

end Directions
