module

public import Addenda.Limits.BandGapUniformRoots

/-!
# Linear disk bounds for affine subsets of regular polygons in normalized coordinates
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

variable {x y a b w z : ℂ} {k h : ℕ}

theorem unit_disk_count (hh : 0 < h) (hs : S ⊆ roots h)
    (hm : 2*h ≤ 3*S.card) : Frost.DiskCount S 24 1 := by
  intro z r hr
  let T := S.filter fun p => ‖p-z‖ ≤ r
  by_cases hn : T.card ≤ 1
  · exact le_max_of_le_left (by exact_mod_cast hn)
  apply le_max_of_le_right
  have hd (x) (hx : x ∈ T) (y) (hy : y ∈ T) : ‖x-y‖ ≤ 2*r := by
    rw [← sub_sub_sub_cancel_right x y z, two_mul]
    exact norm_sub_le_of_le (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hle := group_diameter hh (Subset.trans (filter_subset _ _) hs) (lt_of_not_ge hn) hd
  have he : 2 * (h:ℝ) ≤ 3 * S.card := by exact_mod_cast hm
  rw [Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_right he hr]

theorem fits_disk_count (hp : 2 < P.card) (hi : Isotropic P) (hf : Jet.fits P)
    (hm : 2*(lines P).card ≤ 3*P.card) : Frost.DiskCount P 24 1 := by
  obtain ⟨F,hF⟩ := hf
  have hh : 0 < (lines P).card := by
    rw [card_lines]
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
    exact card_pos.mpr ⟨_,code_sub_mem ha hb hne⟩
  have hb (x) (hx : x ∈ P.image F) : ‖x‖ ≤ 1 := (roots_unit hh (hF hx)).le
  refine disk_pull (contraction_ball (card_pos.mp (by omega)) hi hb)
    (unit_disk_count hh hF ?_)
  rwa [card_image_of_injective _ F.injective]

end BandGap

end Directions
