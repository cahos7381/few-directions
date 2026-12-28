module

public import Directions.Margin.Sift28ScreenUpper

/-!
# Planar screens and observation bounds after deletion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal
open Trace Slab Trace.SampleScreen

variable {Q : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {C α : ℝ}

theorem retained_nonempty (h : Retained Q μ C α) (i : ℕ) : (Q i).Nonempty :=
  card_pos.mp (h.positive i)

theorem retained_sequence (h : Retained Q μ C α) : Sequence Q := by
  refine ⟨h.size,Eventually.of_forall fun i => ⟨h.regular i,Nat.zero_le _,?_,h.nochief i⟩⟩
  have hh : ((lines (Q i)).card : ℝ) ≤ 2 * (Q i).card := by
    linarith [h.ratio i, Nat.cast_nonneg (α := ℝ) (Q i).card]
  exact_mod_cast hh

theorem retained_bound (h : Retained Q μ C α) (o : ℂ) :
    HorizontalBound (centered μ o) (radius o) := by
  apply (ae_map_iff (axis_continuous o).measurable.aemeasurable
    (measurableSet_le (show Measurable (fun z : ℝ × ℝ => |z.1|) by fun_prop)
      measurable_const)).mpr
  filter_upwards [h.cloud.compact] with p hp
  exact (abs_sub p.re o.re).trans
    (add_le_add ((Complex.abs_re_le_norm p).trans hp) le_rfl)

theorem retained_screen [IsFiniteMeasure Λ] (h : Retained Q μ C α)
    (hl : DirectionLimit Q Λ) (o : ℂ) : PlaneScreen (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have hn := axis_noLines h.line o
  exact plane_screen (retained_sequence h) (sample_bands h.limit (retained_nonempty h) hn)
    (sample_internal h.limit (retained_nonempty h) hn) (label_upper_limit h.regular hl)

theorem retained_observation [IsFiniteMeasure Λ] (h : Retained Q μ C α)
    (hl : DirectionLimit Q Λ) (o : ℂ) : ObservationBound (centered μ o) (chartLaw Λ) := by
  have := h.probability
  have hn := axis_noLines h.line o
  exact sample_observation (retained_nonempty h) (retained_sequence h) (label_upper_limit h.regular hl)
    (mask_sample h.limit (retained_nonempty h) hn) hn

end Directions.BandGap.Sift
