module

public import Directions.Rigidity.BandGapSlopesNear
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Densities of rational horizontal cuts relative to the observation measure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α : Type} [MeasurableSpace α]
variable {η : Measure (α × ℝ)} {ν : Measure α}
variable {D : ℚ → α → ENNReal} {U : Set α} {a : α}
variable {L x y : ℝ} {r s : ℚ}


def cutMeasure (η : Measure (α × ℝ)) (r : ℚ) :=
  (η.restrict (Prod.snd ⁻¹' Set.Iic (r:ℝ))).fst

def cutDensity (η : Measure (α × ℝ)) (ν : Measure α) (r : ℚ) :=
  (cutMeasure η r).rnDeriv ν

theorem cut_apply (η : Measure (α × ℝ)) (r : ℚ) (hu : MeasurableSet U) :
    cutMeasure η r U = η (U ×ˢ Set.Iic (r:ℝ)) := by
  rw [cutMeasure,Measure.fst_apply hu,Measure.restrict_apply (measurable_fst hu)]
  rfl

theorem cut_mono (η : Measure (α × ℝ)) : Monotone (cutMeasure η) := by
  intro r s hrs
  exact Measure.fst_mono (Measure.restrict_mono_set η (Set.preimage_mono
    (Set.Iic_subset_Iic.mpr (Rat.cast_le.mpr hrs))))

theorem cut_le (h : η.fst ≤ ν) (r : ℚ) : cutMeasure η r ≤ ν :=
  (Measure.fst_mono Measure.restrict_le_self).trans h

theorem cut_finite [IsFiniteMeasure η] (r : ℚ) : IsFiniteMeasure (cutMeasure η r) := by
  unfold cutMeasure
  infer_instance

theorem cut_integral [IsFiniteMeasure η] [IsFiniteMeasure ν] (h : η.fst ≤ ν)
    (hu : MeasurableSet U) (r : ℚ) :
    (∫⁻ u in U, cutDensity η ν r u ∂ν) = η (U ×ˢ Set.Iic (r:ℝ)) := by
  have := cut_finite (η:=η) r
  rw [← cut_apply η r hu]
  exact Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (cut_le h r)) hu

theorem cut_density_mono [IsFiniteMeasure η] [IsFiniteMeasure ν] (h : η.fst ≤ ν)
    (hrs : r ≤ s) : cutDensity η ν r ≤ᵐ[ν] cutDensity η ν s := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv _ _) ?_
  intro U hu _
  rw [cut_integral h hu,cut_integral h hu,← cut_apply η r hu,← cut_apply η s hu]
  exact cut_mono η hrs U

end BandGap

end Directions
