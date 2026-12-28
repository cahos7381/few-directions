module

public import Directions.Rigidity.BandGapQuantileOrder

/-!
# A pointwise ordered measurable version of all cut densities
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


theorem cut_law_exists [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : η.fst ≤ ν) (hb : ∀ᵐ z ∂η, L ≤ z.2) :
    ∃ D, CutLaw η ν D L := by
  obtain ⟨S,hS,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (ordered_cuts_ae h hb))
  let D := fun r => Sᶜ.indicator (cutDensity η ν r)
  refine ⟨D,⟨fun r => (Measure.measurable_rnDeriv _ _).indicator hm.compl,?_,?_⟩⟩
  · intro a
    by_cases ha : a ∈ S
    · simp [OrderedCuts,D,ha]
    have h₁ : OrderedCuts (cutDensity η ν) L a := by_contra fun he => ha (hS he)
    simpa [OrderedCuts,D,ha] using h₁
  intro U hu r
  rw [← cut_integral h hu r]
  have h₁ : ∀ᵐ a ∂ν, a ∉ S := by simp only [ae_iff,not_not]; exact hz
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h₁] with a ha
  exact Set.indicator_of_mem ha _

theorem cut_ne_top (h : CutLaw η ν D L) (r : ℚ) (a : α) : D r a ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt ((h.ordered a).1 r) ENNReal.one_lt_top)

theorem cut_height_le (h : CutLaw η ν D L) (r : ℚ) (a : α) :
    (D r a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((h.ordered a).1 r)

end BandGap

end Directions
