module

public import Directions.Reduction.BandGapRadiusVariance

/-!
# A distant observer fills a narrow cone of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

def sectorLabels (P : Finset ℂ) (u : ℂ) := node (codes P) (1/50) (code u)

theorem cone_subset (P : Finset ℂ) (u : ℂ) : sectorLabels P u ⊆ codes P :=
  fun _ h => (mem_node.mp h).1

theorem outside_cone (hu : ‖u‖ = 1) (hp : p ∈ P) (hq : q ∈ P)
    (h : ‖p-q‖ < 100 * |det u p - det u q|) :
    code (p-q) ∈ codes P \ sectorLabels P u := by
  have hne : p ≠ q := by
    intro he
    simp [he] at h
  refine mem_sdiff.mpr ⟨code_sub_mem hp hq hne, ?_⟩
  intro hc
  have hd : dist (code u) (code (p-q)) ≤ 2 * (1/100) := by
    rw [show (2:ℝ) * (1/100) = 1/50 by norm_num]
    exact (mem_node.mp hc).2
  linarith [height_of_label hu hne hd]

theorem far_observer (hg : General P) (hx : x ∈ P) (hr : 512 < ‖x‖) :
    ∃ u, ‖u‖ = 1 ∧ (core P).card ≤ (sectorLabels P u).card := by
  have hpos : 0 < ‖x‖ := by linarith
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ hpos.ne']
  have he : code u = code x := code_smul _ (by positivity)
  have hn : x ∉ core P := by
    intro h
    linarith [(mem_core.mp h).2]
  refine ⟨u, hu, ?_⟩
  rw [← card_image_of_injOn (hg.fan_injective hx (core_subset P) hn)]
  refine card_le_card (image_subset_iff.mpr ?_)
  intro p hp
  have hne : p ≠ x := fun h => hn (h ▸ hp)
  refine mem_node.mpr ⟨code_sub_mem (core_subset P hp) hx hne, ?_⟩
  have hb := (mem_core.mp hp).2
  have hc : 2 * ‖p-0‖ ≤ 1/50 * ‖p-x‖ := by
    rw [sub_zero, norm_sub_rev]
    linarith [norm_sub_norm_le x p]
  have hd := label_of_short_move (norm_pos_iff.mp hpos).symm hne hc
  rw [code_sub_swap 0 x, sub_zero] at hd
  rw [he]
  exact hd

end BandGap

end Directions
