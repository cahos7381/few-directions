module

public import Addenda.Limits.BandGapUniformDual

/-!
# Whitening maps and maps into the unit disk are contractions on isotropic samples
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

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

variable {F : PlaneMap}

def ShortMap (F : PlaneMap) := ∀ p q, ‖F p - F q‖ ≤ ‖p-q‖

theorem contraction (hp : P.Nonempty) (hn : Isotropic P)
    (h : ∀ u : ℂ, ‖u‖ = 1 → mass (P.image F) (det u) ≤ P.card) :
    ShortMap F := by
  intro p q
  by_cases he : F p - F q = 0
  · rw [he,norm_zero]
    exact norm_nonneg _
  obtain ⟨u,hu,hd⟩ := axis he
  have hv := h u hu
  rw [dual_mass hn F u] at hv
  have hh : ‖dualAxis F u‖^2 * P.card ≤ 1 * (P.card:ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) (sq_nonneg (det u (F 0)))]
  have h₁ := le_of_mul_le_mul_right hh (Nat.cast_pos.mpr (card_pos.mpr hp))
  have h₂ : ‖dualAxis F u‖ ≤ 1 := by nlinarith
  rw [← hd, affine_sub, dual_det_linear]
  have hi : (conj (dualAxis F u) * (p-q)).im = det (dualAxis F u) (p-q) := by
    simp [det]
    ring
  rw [← hi]
  refine (im_le_norm _).trans ?_
  rw [norm_mul, norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) h₂

theorem contraction_normalized (hp : P.Nonempty) (hn : Isotropic P)
    (hi : Isotropic (P.image F)) : ShortMap F := by
  apply contraction hp hn
  intro u hu
  rw [(hi u hu).2, card_image_of_injective _ F.injective]

theorem contraction_ball (hp : P.Nonempty) (hn : Isotropic P)
    (hi : ∀ z ∈ P.image F, ‖z‖ ≤ 1) : ShortMap F := by
  apply contraction hp hn
  intro u hu
  have hc : (P.card:ℝ) = ∑ _z ∈ P.image F, (1:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one, card_image_of_injective _ F.injective]
  rw [hc, mass]
  refine sum_le_sum fun z hz => ?_
  have hh := (det_bound hu z).trans (hi z hz)
  nlinarith [sq_abs (det u z), abs_nonneg (det u z)]

end BandGap

end Directions
