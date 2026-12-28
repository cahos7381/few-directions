module

public import Directions.Rigidity.BandGapQuantileUnique

/-!
# Conditional subprobability measures from the horizontal quantile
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

variable {β : Type} [MeasurableSpace β] {g : α × ℝ → β} {E : Set (α × β)}


def quantileMeasure (D : ℚ → α → ENNReal) (g : α × ℝ → β) (a : α) :=
  (volume.restrict (Prod.mk a ⁻¹' cutDomain D)).map
    (fun t => g (horizontalMap D (a,t)))

theorem quantile_apply (h : CutLaw η ν D L) (hg : Measurable g)
    (a : α) {T : Set β} (ht : MeasurableSet T) :
    quantileMeasure D g a T = volume (Prod.mk a ⁻¹'
      (horizontalMap D ⁻¹' (g ⁻¹' T) ∩ cutDomain D)) := by
  have hm : Measurable (fun t => g (horizontalMap D (a,t))) :=
    hg.comp ((horizontal_map_measurable h).comp (measurable_prodMk_left (x:=a)))
  rw [quantileMeasure,Measure.map_apply hm ht,Measure.restrict_apply (hm ht)]
  rfl

theorem quantile_mass (h : CutLaw η ν D L) (hg : Measurable g) (a : α) :
    quantileMeasure D g a Set.univ ≤ 1 := by
  rw [quantile_apply h hg a MeasurableSet.univ]
  have hs : Prod.mk a ⁻¹' (horizontalMap D ⁻¹' (g ⁻¹' Set.univ) ∩ cutDomain D)
      ⊆ Set.Ico 0 1 := fun _ hw => cut_domain_unit h hw.2
  refine (measure_mono hs).trans ?_
  simp [Real.volume_Ico]

theorem quantile_finite (h : CutLaw η ν D L) (hg : Measurable g) (a : α) :
    IsFiniteMeasure (quantileMeasure D g a) :=
  ⟨(quantile_mass h hg a).trans_lt ENNReal.one_lt_top⟩

def markValue (g : α × ℝ → β) (w : α × ℝ) := (w.1,g w)

theorem mark_measurable (hg : Measurable g) : Measurable (markValue g) :=
  measurable_fst.prodMk hg

theorem quantile_section (h : CutLaw η ν D L) (hg : Measurable g)
    (he : MeasurableSet E) (a : α) :
    quantileMeasure D g a (Prod.mk a ⁻¹' E) =
      volume (Prod.mk a ⁻¹' (horizontalMap D ⁻¹' (markValue g ⁻¹' E) ∩ cutDomain D)) := by
  rw [quantile_apply h hg a (measurable_prodMk_left he)]
  rfl

end BandGap

end Directions
