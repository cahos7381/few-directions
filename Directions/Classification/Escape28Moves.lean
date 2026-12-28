module

public import Directions.Classification.Escape28Pack
public import Directions.Margin.Sift27Nearby

/-!
# Perturbations inside a disjoint enlarged angular window
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Sift Wiring.Sectors

variable {P D : Finset ℂ} {q t r s : ℝ} {a L : ℕ} {x y z u v d : ℂ}

/-- Only two smallness conditions are used in the repeated-label argument. -/
structure Size (q t : ℝ) : Prop where
  pos : 0 < q
  small : 16*q ≤ 1
  start : 0 < t
  tiny : 4*t ≤ q
  square : t ≤ q^2

theorem Slice.size (h : Slice P D a L s r q t) (hs : 16*s ≤ 1) : Size q t := by
  have hp := h.pos
  have hq : 16*q ≤ 1 := by linarith [h.small]
  have ht := h.thin.trans (pow_le_pow_of_le_one hp.le (by linarith) (by decide : 2 ≤ 8))
  exact ⟨hp,hq,h.start,by nlinarith,ht⟩

theorem Size.scale (h : Size q t) : 2*t ≤ t/q^2 := by
  have hp := h.pos
  have ht := h.start
  have hq := h.small
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (show 2*q^2 ≤ 1 by nlinarith) ht.le]

theorem Size.short (h : Size q t) : 2*t^2 < t := by
  nlinarith [h.small,h.start,h.tiny,h.pos]

theorem Size.enlarge (h : Size q t) (hc : code u ∈ node (codes P) t d) :
    code u ∈ node (codes P) (t/q^2) d :=
  node_mono _ _ (by linarith [h.scale,h.start]) hc

theorem Size.move (h : Size q t) (hc : code u ∈ node (codes P) t d)
    (hy : y ∈ P) (hx : x ∈ P) (hu : 0 < ‖u‖)
    (hm : 4*q^2*‖y-x-u‖ ≤ t*‖u‖) :
    y ≠ x ∧ code (y-x) ∈ node (codes P) (t/q^2) d := by
  have hp := h.pos
  have ht := h.start
  have hv : y ≠ x := by
    intro he
    rw [he,sub_self,zero_sub,norm_neg] at hm
    have hh := le_of_mul_le_mul_right hm hu
    linarith [h.square]
  have hb : 2*‖u-(y-x)‖ ≤ (t/q^2/2)*‖u-0‖ := by
    rw [norm_sub_rev,sub_zero]
    field_simp
    linarith
  have hd := label_of_short_move (sub_ne_zero.mpr hv) (norm_pos_iff.mp hu) hb
  rw [sub_zero,sub_zero,dist_comm] at hd
  refine ⟨hv,mem_node.mpr ⟨code_sub_mem hy hx hv,?_⟩⟩
  exact (dist_triangle d (code u) (code (y-x))).trans
    (by linarith [(mem_node.mp hc).2,h.scale])

theorem Size.long (h : Size q t) (hc : code u ∈ node (codes P) t d)
    (hy : y ∈ P) (hx : x ∈ P) (hu : q ≤ ‖u‖) (hm : ‖y-x-u‖ ≤ 2*t) :
    y ≠ x ∧ code (y-x) ∈ node (codes P) (t/q^2) d := by
  apply h.move hc hy hx (h.pos.trans_le hu)
  have hp := h.pos
  have ht := h.start
  have hq := h.small
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*q^2)
  have h₂ := mul_le_mul_of_nonneg_left (show 8*q^2 ≤ q by nlinarith) ht.le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hu ht.le]

theorem Size.visible (h : Size q t) (hc : code (z-x) ∈ node (codes P) t d)
    (hy : y ∈ P) (hx : x ∈ P) (hu : q ≤ ‖z-x‖) (hm : ‖y-z‖ ≤ 2*t) :
    y ≠ x ∧ code (y-x) ∈ node (codes P) (t/q^2) d := by
  apply h.long hc hy hx hu
  rwa [sub_sub_sub_cancel_right]

theorem Size.mass (h : Size q t) (hg : General P)
    (hc : code (z-x) ∈ node (codes P) t d)
    (hx : x ∈ P) (hu : q ≤ ‖z-x‖) :
    (P.filter fun y => ‖y-z‖ ≤ 2*t).card ≤ (node (codes P) (t/q^2) d).card := by
  let V := P.filter fun y => ‖y-z‖ ≤ 2*t
  have hs : V ⊆ P := filter_subset _ _
  have hn : x ∉ V := fun he => (h.visible hc hx hx hu (mem_filter.mp he).2).1 rfl
  exact card_le_card_of_injOn (fan x)
    (fun y hy => (h.visible hc (hs hy) hx hu (mem_filter.mp hy).2).2)
    (hg.fan_injective hx hs hn)

end Directions.BandGap.Escape28
