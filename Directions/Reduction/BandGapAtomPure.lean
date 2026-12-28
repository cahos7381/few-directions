module

public import Directions.Reduction.BandGapAtomWeighted

/-!
# Excluding all atom masses using the weighted direction inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem not_pure (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, General (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ¬ (∀ᵐ z ∂μ, z ∈ atoms μ) := by
  intro ha
  obtain ⟨V, hv, hcol, hmass⟩ := many_atoms hl hp hn ha
  obtain ⟨r, δ, hr, hr', hd, hs, hs', hf⟩ := common_scale V
  obtain ⟨i, hi, hm', hlarge⟩ := ((parcel_eventually hl hp hv hr hr').and
    ((hm (1/20) (by norm_num)).and
      (hsize.eventually (eventually_ge_atTop (20*(lines V).card + 1))))).exists
  have hw := weighted_mass (hg i) hcol hr hd hs hs' hf hi
  have hlarge' : 20*((lines V).card:ℝ) + 1 ≤ (P i).card := by exact_mod_cast hlarge
  have hpos : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  linarith [mul_lt_mul_of_pos_right hmass hpos]

/-- A single atom would exhaust the measure by atoms on a finite union of lines. -/
theorem limit_no_atoms (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) : NullSingletonClass μ := by
  have hm' : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card := by
    filter_upwards [hm (1/2) (by norm_num)] with i hi
    norm_num at hi
    exact_mod_cast hi
  have ho := localized hl hp hn hdiam hg hsize hm' hc
  refine ⟨fun x => ?_⟩
  by_contra h
  have hx : x ∈ atoms μ := pos_iff_ne_zero.mpr h
  have ha := supported_on_atoms hl hp hn (fun i => (hg i).gen) hm' ho hx
  exact not_pure hl hp hn (fun i => (hg i).gen) hsize hm ha

end BandGap

end Directions
