module

public import Directions.Reduction.BandGapCloudAxes

/-!
# A bounded normalized affine image for every finite sample
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {S : Finset ℂ} {p q : ℂ} {c a b : ℝ}

theorem regular_normalization (hs : Regular S) (hn : 2 < S.card) :
    ∃ F : PlaneMap, Regular (S.image F) ∧ Isotropic (S.image F) := by
  have hp : S.Nonempty := card_pos.mp (by omega)
  have hx := horiz_mass hs hn
  have hy := residual_mass hs.gen hn (regression S)
  have ha := axisScale_pos hp hx
  have hb := axisScale_pos hp hy
  obtain ⟨F,hf,hg⟩ := triangular_axes S ha hb (regression S)
  refine ⟨F, preserve_separation hs ha hf, ?_⟩
  intro u hu
  refine ⟨image_center hp u hf hg, ?_⟩
  rw [mass, sum_image F.injective.injOn, card_image_of_injective _ F.injective]
  simp_rw [image_coordinates u hf hg]
  exact white_projection hx hy (residual_orthogonal hs hn) u hu

theorem plane_normalization (hg : General S) (hn : 2 < S.card) :
    ∃ F : PlaneMap, Regular (S.image F) ∧ Isotropic (S.image F) := by
  obtain ⟨G,hG⟩ := shear_separates S
  have hs : Regular (S.image G) := ⟨hg.image_affine G, hG⟩
  have hn' : 2 < (S.image G).card := by rwa [card_image_of_injective _ G.injective]
  obtain ⟨H, hH⟩ := regular_normalization hs hn'
  rw [image_image] at hH
  exact ⟨G.trans H,hH⟩

theorem normalized_finite (hg : General S) (hn : 2 < S.card)
    (hm : ((lines S).card:ℝ) ≤ 8/5 * S.card) :
    ∃ F : PlaneMap, Regular (S.image F) ∧ Isotropic (S.image F) ∧
      ∀ p ∈ S.image F, ‖p‖ ≤ 512 := by
  obtain ⟨F,hF,hI⟩ := plane_normalization hg hn
  refine ⟨F,hF,hI,radius_bound hF.gen hI ?_⟩
  rwa [card_lines_affine, card_image_of_injective _ F.injective]

end BandGap

end Directions
