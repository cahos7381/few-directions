module

public import Directions.Rigidity.BandGapQuantileValue

/-!
# Measurability of the horizontal quantile map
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


theorem horizontal_preimage (h : CutLaw η ν D L) (x : ℝ) :
    horizontalValue D ⁻¹' Set.Iio x ∩ cutDomain D =
      ⋃ q : BelowRat x, cutGraph D q.val := by
  ext w
  rw [Set.mem_inter_iff,Set.mem_iUnion]
  constructor
  · exact fun hw => (horizontal_lt h hw.2 x).mp hw.1
  rintro ⟨q,hq⟩
  have hw : w ∈ cutDomain D := Set.mem_iUnion.mpr ⟨q.val,hq⟩
  exact ⟨(horizontal_lt h hw x).mpr ⟨q,hq⟩,hw⟩

theorem horizontal_measurable (h : CutLaw η ν D L) : Measurable (horizontalValue D) := by
  apply measurable_of_Iio
  intro x
  have he : horizontalValue D ⁻¹' Set.Iio x =
      (horizontalValue D ⁻¹' Set.Iio x ∩ cutDomain D) ∪
      ({_w : α × ℝ | 0 < x} ∩ (cutDomain D)ᶜ) := by
    ext w
    by_cases hw : w ∈ cutDomain D
    · simp [hw]
    simp [hw,horizontal_off hw]
  rw [he,horizontal_preimage h]
  exact (MeasurableSet.iUnion fun q : BelowRat x => cut_graph_measurable h q.val).union
    ((MeasurableSet.const _).inter (cut_domain_measurable h).compl)

def horizontalMap (D : ℚ → α → ENNReal) (w : α × ℝ) := (w.1,horizontalValue D w)

theorem horizontal_map_measurable (h : CutLaw η ν D L) : Measurable (horizontalMap D) :=
  measurable_fst.prodMk (horizontal_measurable h)

def horizontalLaw (ν : Measure α) (D : ℚ → α → ENNReal) :=
  ((ν.prod volume).restrict (cutDomain D)).map (horizontalMap D)

end BandGap

end Directions
