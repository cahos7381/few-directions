module

public import Directions.Rigidity.BandGapQuantileClean

/-!
# Subgraphs on a single auxiliary real interval realize the rational cuts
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


def cutGraph (D : ℚ → α → ENNReal) (q : ℚ) :=
  {w : α × ℝ | 0 ≤ w.2 ∧ w.2 < (D q w.1).toReal}

def cutDomain (D : ℚ → α → ENNReal) := ⋃ q, cutGraph D q

theorem cut_graph_measurable (h : CutLaw η ν D L) (q : ℚ) :
    MeasurableSet (cutGraph D q) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((h.meas q).ennreal_toReal.comp measurable_fst))

theorem cut_domain_measurable (h : CutLaw η ν D L) :
    MeasurableSet (cutDomain D) :=
  MeasurableSet.iUnion (cut_graph_measurable h)

theorem cut_domain_unit (h : CutLaw η ν D L) :
    cutDomain D ⊆ Prod.snd ⁻¹' Set.Ico (0:ℝ) 1 := by
  intro w hw
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hw
  exact ⟨hq.1,hq.2.trans_le (cut_height_le h q w.1)⟩

theorem cut_graph_mono (h : CutLaw η ν D L) : Monotone (cutGraph D) := by
  intro r s hrs w hw
  exact ⟨hw.1,hw.2.trans_le (ENNReal.toReal_mono
    (cut_ne_top h s _) ((h.ordered w.1).2.1 r s hrs))⟩

theorem cut_graph_mass [IsFiniteMeasure ν] (h : CutLaw η ν D L)
    (hu : MeasurableSet U) (r : ℚ) :
    (ν.prod volume) (Prod.fst ⁻¹' U ∩ cutGraph D r) = η (U ×ˢ Set.Iic (r:ℝ)) := by
  have he : Prod.fst ⁻¹' U ∩ cutGraph D r = cutGraph D r ∩ (U ×ˢ Set.univ) := by
    ext w
    simp [and_comm]
  rw [he,← Measure.restrict_apply (cut_graph_measurable h r),← Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_apply (cut_graph_measurable h r),← h.mass U hu r]
  refine lintegral_congr fun a => ?_
  change volume (Set.Ico 0 (D r a).toReal) = D r a
  rw [Real.volume_Ico,sub_zero,ENNReal.ofReal_toReal (cut_ne_top h r a)]

end BandGap

end Directions
