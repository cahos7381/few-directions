module

public import Directions.Margin.Sift28Normalize
public import Directions.Margin.Sift27Finite

/-!
# A uniform admissible radius for every fixed deletion precision
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ : Measure ℂ} {P : ℕ → Finset ℂ} {a : ℕ} {R δ : ℝ}

theorem thin_coarse {S : Finset ℂ} (ha : 0 < a) (he : Coarse S R (a:ℝ)⁻¹) :
    Thin S a R := by
  intro x hx
  have hsub : far S R x ⊆ S := filter_subset _ _
  have hc : ((S \ far S R x).card:ℝ) = S.card - ((far S R x).card:ℝ) := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hfar : (1-(a:ℝ)⁻¹) * S.card ≤ ((far S R x).card:ℝ) := he x hx
  have hi : ((S \ far S R x).card:ℝ) ≤ S.card / (a:ℝ) := by
    rw [div_eq_mul_inv]
    linarith
  exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < a)).mp hi

theorem thin_scale (h : Ambient P μ) (ha : 4 ≤ a) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ (R/2)^2 ≤ (a:ℝ)⁻¹ ∧ ∀ᶠ i in atTop, Thin (P i) a R := by
  have := h.probability
  have := h.diffuse
  have hp : 0 < a := by omega
  have he : (0:ℝ) < (a:ℝ)⁻¹ := by positivity
  obtain ⟨R,hR,hR',hc⟩ := coarse_scale h.limit h.nonempty h.isotropic (diameter_bound h.bounded) he
  have hR₁ : R ≤ 1 := hR'.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
  refine ⟨R,hR,hR₁,?_,hc.mono fun i hi => thin_coarse hp hi⟩
  nlinarith

theorem eventual_choice (h : Ambient P μ) (ha : 4 ≤ a) (hδ : 68 * (a:ℝ)⁻¹ ≤ δ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ᶠ i in atTop, ∃ A ⊆ P i, Grouped (P i) A δ ∧ Power (P i) A C α := by
  obtain ⟨R,hr,hu,hcut,hthin⟩ := thin_scale h ha
  obtain ⟨C,α,N,hC,hα,hf⟩ := finite ha hδ (by norm_num : (1:ℝ) ≤ 1024) hr hu hcut
  refine ⟨C,α,hC,hα,?_⟩
  filter_upwards [hthin, h.size.eventually (eventually_ge_atTop N)] with i hi hn
  exact hf _ (h.regular i).gen (h.isotropic i) hn (directions_two (ratio_eight_fifths (h.ratio i)))
    (diameter_bound h.bounded i) hi (h.nochief i)

end Directions.BandGap.Sift
