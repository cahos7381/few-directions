module

public import Addenda.Limits.BandGapUniformContraction

/-!
# The uniform no-chief estimate needs no assumption on real coordinates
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

theorem disk_pull {F : PlaneMap} (hs : ShortMap F)
    (h : Frost.DiskCount (P.image F) C α) : Frost.DiskCount P C α := by
  intro z r hr
  have hi : (P.filter (fun p => ‖p-z‖ ≤ r)).image F ⊆
      (P.image F).filter (fun p => ‖p-F z‖ ≤ r) := by
    refine image_subset_iff.mpr ?_
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem F h₁,(hs p z).trans h₂⟩
  have hh := card_le_card hi
  rw [card_image_of_injective _ F.injective] at hh
  have he := h (F z) r hr
  rw [card_image_of_injective _ F.injective] at he
  exact (Nat.cast_le.mpr hh).trans he

theorem uniform_nochief :
    ∃ N : ℕ, ∀ S : Finset ℂ, General S → Isotropic S → N+3 ≤ S.card →
      ¬ Chief S 2 → ((lines S).card:ℝ) ≤ (3/2 + tolerance N) * S.card →
      Frost.DiskCount S ((N:ℝ)+1) (tolerance N) := by
  obtain ⟨N,hN⟩ := uniform_index
  refine ⟨N, ?_⟩
  intro S hg hi hn hc hm
  obtain ⟨F,hF,hw⟩ := plane_normalization hg (by omega)
  refine disk_pull (contraction_normalized (card_pos.mp (by omega)) hi hw)
    (hN _ hF hw ?_ (fun h => hc (ViewPencils.pull_chief F h)) ?_)
  · rwa [card_image_of_injective _ F.injective]
  rwa [card_image_of_injective _ F.injective, card_lines_affine]

end BandGap

end Directions
