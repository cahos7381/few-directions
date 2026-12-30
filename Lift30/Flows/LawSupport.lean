/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LawMean

/-!
# A typical mark belongs to the support of its own empirical law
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

theorem root_positive (hT : MeasurePreserving T μ μ) (hf : Measurable f)
    {A : Set K} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, f ω ∈ A → 0 < (law T f ω : Measure K) A := by
  let B := {ω | (law T f ω : Measure K) A = 0}
  have hl : Measurable (fun ω => (law T f ω : Measure K)) :=
    measurable_subtypeVal.comp (measurable_law_map hT.measurable hf)
  have hB : MeasurableSet B := measurableSet_eq_fun
    ((Measure.measurable_coe hA).comp hl) measurable_const
  have ht := restrict_invariant hT hB (fun ω => by simp [B, law_invariant])
  have he : (μ.restrict B) (f ⁻¹' A) = 0 := by
    rw [← Measure.map_apply hf hA, ← law_mean ht hf, Measure.bind_apply hA hl.aemeasurable]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_mem hB)
  filter_upwards [(ae_restrict_iff' hB).mp (measure_eq_zero_iff_ae_notMem.mp he)] with ω hω
  exact fun hw => pos_iff_ne_zero.mpr fun hz => hω hz hw

theorem root_support (hT : MeasurePreserving T μ μ) (hf : Measurable f) :
    ∀ᵐ ω ∂μ, f ω ∈ (law T f ω : Measure K).support := by
  have h (A : Set K) (hA : A ∈ countableBasis K) :=
    root_positive hT hf (isOpen_of_mem_countableBasis hA).measurableSet
  filter_upwards [(ae_ball_iff (countable_countableBasis K)).mpr h] with ω hω
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V, hV, hv, hsub⟩ := (isBasis_countableBasis K).mem_nhds_iff.mp hU
  exact (hω V hV hv).trans_le (measure_mono hsub)

end Directions.BandGap.Lift.Average
