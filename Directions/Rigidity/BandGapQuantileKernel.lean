module

public import Directions.Rigidity.BandGapQuantileSample

/-!
# Disintegration with a lower bounded real target and measurable reconstruction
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


theorem quantile_section_measurable (h : CutLaw η ν D L) (hg : Measurable g)
    (he : MeasurableSet E) :
    Measurable (fun a => quantileMeasure D g a (Prod.mk a ⁻¹' E)) := by
  simp_rw [quantile_section h hg he]
  exact measurable_measure_prodMk_left
    (((horizontal_map_measurable h) ((mark_measurable hg) he)).inter (cut_domain_measurable h))

theorem quantile_disintegrate [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : CutLaw η ν D L) (hg : Measurable g) (he : MeasurableSet E) :
    η (markValue g ⁻¹' E) = ∫⁻ a, quantileMeasure D g a (Prod.mk a ⁻¹' E) ∂ν := by
  have hm := (mark_measurable hg) he
  have hx := (horizontal_map_measurable h) hm
  rw [← horizontal_law_eq h,horizontalLaw,Measure.map_apply (horizontal_map_measurable h) hm,
    Measure.restrict_apply hx,Measure.prod_apply (hx.inter (cut_domain_measurable h))]
  exact lintegral_congr fun a => (quantile_section h hg he a).symm

theorem bounded_real_disintegration [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : η.fst ≤ ν) (hb : ∀ᵐ z ∂η, L ≤ z.2) (hg : Measurable g) :
    ∃ K : α → Measure β, (∀ a, K a Set.univ ≤ 1) ∧
      (∀ E : Set (α × β), MeasurableSet E →
        Measurable (fun a => K a (Prod.mk a ⁻¹' E))) ∧
      (∀ E : Set (α × β), MeasurableSet E →
        η (markValue g ⁻¹' E) = ∫⁻ a, K a (Prod.mk a ⁻¹' E) ∂ν) := by
  obtain ⟨D,hd⟩ := cut_law_exists h hb
  exact ⟨quantileMeasure D g,quantile_mass hd hg,
    fun _ he => quantile_section_measurable hd hg he,
    fun _ he => quantile_disintegrate hd hg he⟩

end BandGap

end Directions
