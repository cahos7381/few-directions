module

public import Directions.Rigidity.BandGapQuantileRectangle

/-!
# The conditional quantile has the exact prescribed joint distribution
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

variable {w : α × ℝ}


theorem right_iio_measure {ρ : Measure ℝ} (x : ℝ)
    (hf : ρ (Set.Iio (x+1)) ≠ ⊤) :
    Tendsto (fun r => ρ (Set.Iio r)) (𝓝[>] x) (𝓝 (ρ (Set.Iic x))) := by
  have he : (⋂ r > x, Set.Iio r) = Set.Iic x := by
    ext z
    simp only [Set.mem_iInter,Set.mem_Iio,Set.mem_Iic]
    constructor
    · intro h
      exact le_of_not_gt (fun hx => (h z hx).false)
    exact fun h _ hr => h.trans_lt hr
  rw [← he]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iio.nullMeasurableSet)
    (fun _ _ _ h => Set.Iio_subset_Iio h) ⟨x+1,by linarith,hf⟩

theorem ext_iio {ρ σ : Measure ℝ} [IsFiniteMeasure ρ]
    (h : ∀ x, ρ (Set.Iio x) = σ (Set.Iio x)) : ρ = σ := by
  apply Measure.ext_of_Iic
  intro x
  have hs := right_iio_measure x (ρ:=σ) (by rw [← h]; exact measure_ne_top _ _)
  simp_rw [← h] at hs
  exact tendsto_nhds_unique (right_iio_measure x (measure_ne_top ρ _)) hs

def secondSection (η : Measure (α × ℝ)) (U : Set α) :=
  (η.restrict (Prod.fst ⁻¹' U)).snd

theorem second_section_apply (η : Measure (α × ℝ)) (U : Set α)
    {T : Set ℝ} (ht : MeasurableSet T) :
    secondSection η U T = η (U ×ˢ T) := by
  rw [secondSection,Measure.snd_apply ht,Measure.restrict_apply (measurable_snd ht),
    Set.inter_comm]
  rfl

theorem horizontal_law_eq [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : CutLaw η ν D L) : horizontalLaw ν D = η := by
  symm
  apply Measure.ext_prod
  intro U T hu ht
  have : IsFiniteMeasure (secondSection η U) := by unfold secondSection; infer_instance
  have he : secondSection η U = secondSection (horizontalLaw ν D) U := by
    apply ext_iio
    intro x
    rw [second_section_apply _ _ measurableSet_Iio,second_section_apply _ _ measurableSet_Iio,
      horizontal_rectangle h hu]
  rw [← second_section_apply _ _ ht,← second_section_apply _ _ ht,he]

end BandGap

end Directions
