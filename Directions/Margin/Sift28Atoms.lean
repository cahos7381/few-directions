module

public import Directions.Margin.Sift28Basic

/-!
# Atom exclusion at the fixed eight-fifths bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

theorem directions_two {S : Finset ℂ} (hm : ((lines S).card : ℝ) ≤ 8/5 * S.card) :
    (lines S).card ≤ 2 * S.card := by
  have hi : ((lines S).card : ℝ) ≤ 2 * S.card := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast hi

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem not_pure_bounded (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, General (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ i, ((lines (P i)).card : ℝ) ≤ 8/5 * (P i).card) :
    ¬ (∀ᵐ z ∂μ, z ∈ atoms μ) := by
  intro ha
  obtain ⟨V, hv, hcol, hmass⟩ := many_atoms hl hp hn ha
  obtain ⟨r, δ, hr, hr', hd, hs, hs', hf⟩ := common_scale V
  obtain ⟨i, hi, hm', hlarge⟩ := ((parcel_eventually hl hp hv hr hr').and
    ((Eventually.of_forall hm).and
      (hsize.eventually (eventually_ge_atTop (50*(lines V).card + 1))))).exists
  have hw := weighted_mass (hg i) hcol hr hd hs hs' hf hi
  have hlarge' : 50*((lines V).card:ℝ) + 1 ≤ (P i).card := by exact_mod_cast hlarge
  have hpos : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  linarith [mul_lt_mul_of_pos_right hmass hpos]

/-- A single atom would exhaust the measure by atoms on a finite union of lines. -/
theorem limit_no_atoms_bounded (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ i, ((lines (P i)).card : ℝ) ≤ 8/5 * (P i).card) : NullSingletonClass μ := by
  have hm' : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card := by
    exact Eventually.of_forall fun i => directions_two (hm i)
  have ho := localized hl hp hn hdiam hg hsize hm' hc
  refine ⟨fun x => ?_⟩
  by_contra h
  have hx : x ∈ atoms μ := pos_iff_ne_zero.mpr h
  have ha := supported_on_atoms hl hp hn (fun i => (hg i).gen) hm' ho hx
  exact not_pure_bounded hl hp hn (fun i => (hg i).gen) hsize hm ha


theorem atom_control_bounded (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ i, ((lines (P i)).card : ℝ) ≤ 8/5 * (P i).card) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ ∀ p d, μ (rayLine p d) = 0 := by
  have hnul := limit_no_atoms_bounded hl hp hn hdiam hg hsize hc hm
  have hm' := Eventually.of_forall (f := atTop) fun i => directions_two (hm i)
  have ho := no_reconstruction hl hp hn hdiam hg hsize hm' hc
  have hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B :=
    (live_ae μ).mono fun z hz => support_diameter hl hn hdiam hz
  obtain ⟨h₀, h₂⟩ := isotropic_limit hl hn
  exact ⟨hnul, ho, line_null ho hb h₀ h₂⟩

end Directions.BandGap.Sift
