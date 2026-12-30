/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSpecialize
/-!
# Conditioning on a real number field

The fields need not partition the probability space. Each event that all
cross-ratios belong to a given field is invariant up to a null set.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift.LocalRowLaw

open Rank Projective ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {F : Flow Ω}
    {P : Ω → Profile} {K : IntermediateField ℚ ℝ}

theorem transfer (h : LocalRowLaw F μ P) (ha : ν ≪ μ) (hs : F.Stationary ν) :
    LocalRowLaw F ν P := by
  obtain ⟨X,R,hX⟩ := h.represents
  refine ⟨hs,h.single.filter_mono ha.ae_le,⟨X,R,⟨h.source.rank,h.source.marks,h.source.ratios,?_⟩,
    hX.ready,hX.agrees.filter_mono ha.ae_le,fun t a => (hX.shifts t a).filter_mono ha.ae_le⟩,
    h.input.filter_mono ha.ae_le⟩
  intro w
  exact ⟨_,hs.root w.1 w.2,((hX.shifts w.1 w.2).filter_mono ha.ae_le).mono
    fun _ he => ⟨_,he⟩⟩

variable [IsFiniteMeasure μ] [NumberField K]

theorem conditioned (h : LocalRowLaw F μ P) (K : IntermediateField ℚ ℝ) [NumberField K] :
    LocalRowLaw F (cond μ {ω | over K (P ω)}) P := by
  let S := {ω | over K (P ω)}
  have hm : MeasurableSet S := measurable_over h.source K
  have hp (t k : ℤ) : MeasurePreserving (fun ω => F.root ω t k) (cond μ S) (cond μ S) := by
    have he : (fun ω => F.root ω t k) ⁻¹' S =ᵐ[μ] S := by
      filter_upwards [h.shift t k] with ω hw
      exact hw.over_iff K
    have hr := (h.stationary.root t k).restrict_preimage hm
    rw [Measure.restrict_congr_set he] at hr
    exact hr.smul_measure _
  refine h.transfer cond_absolutelyContinuous ⟨fun j => ?_,fun i => ?_,h.stationary.ranks⟩
  · simpa only [Flow.root,F.space.zero] using hp j 0
  simpa only [Flow.root,F.time.zero] using hp 0 i

/-- A conclusion available under any probability law on a field branch can be
pulled back to the original finite measure, without choosing a disintegration. -/
theorem branch (h : LocalRowLaw F μ P)
    {A : Ω → Prop}
    (he : ∀ ν : Measure Ω, IsProbabilityMeasure ν → LocalRowLaw F ν P →
      (∀ᵐ ω ∂ν, Known K (P ω)) → ∀ᵐ ω ∂ν, A ω) :
    ∀ᵐ ω ∂μ, over K (P ω) → A ω := by
  let S := {ω | over K (P ω)}
  have hm : MeasurableSet S := measurable_over h.source K
  apply (ae_restrict_iff' hm).mp
  by_cases hz : μ S = 0
  · rw [Measure.restrict_eq_zero.mpr hz]
    simp
  have hk : ∀ᵐ ω ∂cond μ S, Known K (P ω) := by
    filter_upwards [(h.conditioned K).input,ae_cond_mem hm] with ω hi hw
    exact ⟨⟨hi⟩,hw⟩
  have ha : μ.restrict S ≪ cond μ S :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top μ S))
  exact (he _ (cond_isProbabilityMeasure hz) (h.conditioned K) hk).filter_mono ha.ae_le

end Directions.BandGap.Lift.LocalRowLaw
