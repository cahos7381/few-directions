/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawOrbit

/-!
# The mean of the empirical laws equals the original distribution
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Average

open MeasureTheory Topology TopologicalSpace
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable [Nonempty K] {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {f : Ω → K}
  {μ : Measure Ω} [IsFiniteMeasure μ]

theorem test_ae_upper (hT : MeasurePreserving T μ μ) (hf : Measurable f) (g : C(K, ℝ)) :
    (fun ω => ∫ x, g x ∂(law T f ω : Measure K)) =ᵐ[μ] upper T (g ∘ f) := by
  filter_upwards [empirical hT hf] with ω hω
  exact (hω g).limsup_eq.symm

omit [Nonempty K] [IsFiniteMeasure μ] in
theorem mean_nonneg {ν : Ω → ProbabilityMeasure K} (hν : Measurable ν)
    (he : ∀ g : C(K, ℝ), AEStronglyMeasurable (fun ω => ∫ x, g x ∂(ν ω : Measure K)) μ ∧
      (∫ ω, (∫ x, g x ∂(ν ω : Measure K)) ∂μ) = ∫ ω, g (f ω) ∂μ)
    (g : C(K, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂μ.bind (fun ω => (ν ω : Measure K))) = ∫ ω, g (f ω) ∂μ := by
  have hl : Measurable (fun ω => (ν ω : Measure K)) :=
    measurable_subtypeVal.comp hν
  have hm := (he g).1
  have he' : ∀ ω, ENNReal.ofReal (∫ x, g x ∂(ν ω : Measure K)) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂(ν ω : Measure K) :=
    fun _ => ofReal_integral_eq_lintegral_ofReal (test_integrable g)
      (Eventually.of_forall hg)
  have hp : ∀ᵐ ω ∂μ, 0 ≤ ∫ x, g x ∂(ν ω : Measure K) :=
    Eventually.of_forall fun _ => integral_nonneg hg
  calc
    _ = ∫ ω, (∫ x, g x ∂(ν ω : Measure K)) ∂μ := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg)
            g.continuous.measurable.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae hp hm, Measure.lintegral_bind hl.aemeasurable
          g.continuous.measurable.ennreal_ofReal.aemeasurable]
      simp_rw [he']
    _ = _ := (he g).2

omit [Nonempty K] in
theorem mixture_of_tests {ν : Ω → ProbabilityMeasure K} (hν : Measurable ν)
    (hf : Measurable f)
    (he : ∀ g : C(K, ℝ), AEStronglyMeasurable (fun ω => ∫ x, g x ∂(ν ω : Measure K)) μ ∧
      (∫ ω, (∫ x, g x ∂(ν ω : Measure K)) ∂μ) = ∫ ω, g (f ω) ∂μ) :
    μ.bind (fun ω => (ν ω : Measure K)) = μ.map f := by
  have hl : Measurable (fun ω => (ν ω : Measure K)) :=
    measurable_subtypeVal.comp hν
  have : IsFiniteMeasure (μ.bind (fun ω => (ν ω : Measure K))) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hl.aemeasurable]
    simp
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro b
  let g := b.toContinuousMap
  let c : C(K, ℝ) := ContinuousMap.const K ‖g‖
  have hm := mean_nonneg hν he (g + c)
    (fun x => neg_le_iff_add_nonneg.mp (abs_le.mp (test_bound g x)).1)
  have hn := mean_nonneg hν he c (fun _ => norm_nonneg g)
  simp only [add_apply] at hm
  rw [integral_add (test_integrable g) (test_integrable c),
    integral_add (f := fun ω => g (f ω)) (g := fun ω => c (f ω))
      (integrable_of_bound (g.continuous.measurable.comp hf)
        (fun ω => test_bound g (f ω)))
      (integrable_of_bound (c.continuous.measurable.comp hf) (fun ω => test_bound c (f ω))),
    hn] at hm
  rw [integral_map_of_stronglyMeasurable hf b.continuous.stronglyMeasurable]
  exact add_right_cancel hm

theorem law_mean (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    μ.bind (fun ω => (law T f ω : Measure K)) = μ.map f := by
  refine mixture_of_tests (measurable_law_map hT.measurable hf) hf fun g => ?_
  have he := test_ae_upper hT hf g
  have hi := integrable_upper hT (g.continuous.measurable.comp hf) (fun w => test_bound g (f w))
  exact ⟨(hi.congr he.symm).aestronglyMeasurable,
    (integral_congr_ae he).trans (integral_upper_eq hT (g.continuous.measurable.comp hf)
      (fun w => test_bound g (f w)))⟩

theorem law_ae (hT : MeasurePreserving T μ μ) (hf : Measurable f) {p : K → Prop}
    (h : ∀ᵐ x ∂μ.map f, p x) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂(law T f ω : Measure K), p x := by
  have hl : Measurable (fun ω => (law T f ω : Measure K)) :=
    measurable_subtypeVal.comp (measurable_law_map hT.measurable hf)
  rw [← law_mean hT hf] at h
  exact Measure.ae_ae_of_ae_bind hl.aemeasurable h

end Directions.BandGap.Lift.Average
