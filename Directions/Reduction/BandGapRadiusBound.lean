module

public import Directions.Reduction.BandGapRadiusWide

/-!
# A radius bound from covariance and at most 8n/5 directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

theorem core_transverse (hg : General P) (hn : Isotropic P) (hp : P.Nonempty)
    (hu : ‖u‖ = 1) :
    3/4 * ((core P).card:ℝ) ≤ ((codes P \ sectorLabels P u).card:ℝ) + 1 := by
  by_cases h : ∀ a ∈ core P, ∀ b ∈ core P, det u b - det u a ≤ 1/2
  · have hh : ((core P).card:ℝ) ≤ ((codes P \ sectorLabels P u).card:ℝ) := by
      exact_mod_cast thin_observer hg hn hp hu h
    linarith [Nat.cast_nonneg (α := ℝ) (core P).card]
  push Not at h
  obtain ⟨x,ha,y,hb,hw⟩ := h
  exact wide_cross hg hu ha hb hw

theorem outlier_threshold (hg : General P) (hn : Isotropic P)
    (hx : x ∈ P) (hr : 512 < ‖x‖) :
    8/5 * (P.card:ℝ) < (lines P).card := by
  obtain ⟨u,hu,hfull⟩ := far_observer hg hx hr
  have ht := core_transverse hg hn ⟨x,hx⟩ hu
  have hc : ((core P).card:ℝ) ≤ (sectorLabels P u).card := by exact_mod_cast hfull
  have he : ((codes P \ sectorLabels P u).card:ℝ) + (sectorLabels P u).card =
      (codes P).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (cone_subset P u)
  rw [card_lines]
  linarith [core_mass hn, size_outlier hn hx hr]

/-- Uniform radius bound, with neither an asymptotic nor a weak-limit hypothesis. -/
theorem radius_bound (hg : General P) (hn : Isotropic P)
    (hm : ((lines P).card:ℝ) ≤ 8/5 * P.card) (x : ℂ) (hx : x ∈ P) : ‖x‖ ≤ 512 :=
  le_of_not_gt fun h => hm.not_gt (outlier_threshold hg hn hx h)

theorem diameter_bound (hg : General P) (hn : Isotropic P)
    (hm : ((lines P).card:ℝ) ≤ 8/5 * P.card) (x : ℂ) (hx : x ∈ P)
    (y : ℂ) (hy : y ∈ P) : ‖x-y‖ ≤ 1024 := by
  linarith [norm_sub_le_of_le (radius_bound hg hn hm x hx) (radius_bound hg hn hm y hy)]

end BandGap

end Directions
