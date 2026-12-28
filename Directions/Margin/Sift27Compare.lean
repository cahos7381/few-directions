module

public import Directions.Margin.Sift27Scene

/-!
# Comparison of a repeated direction with local and remote candidate points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A D T : Finset ℂ} {a : ℕ} {q R B : ℝ} {t : ℂ → ℝ} {d e b : ℂ}
variable {s : ℂ → ℂ} {r : ℂ → ℝ} {Y : ℂ → Finset ℂ} {x y z : ℂ}
variable {E F : Finset (ℂ × ℂ)}
variable {w u v : ℂ} {Q : Finset Five}
open Wiring.Sectors

variable (H : Scene P A T a q R B s r t Y d x y)
include H

theorem Scene.visible (hw : w = y ∨ w = s y) (hu : u ∈ P)
    (huw : ‖u-w‖ ≤ 2 * t d) :
    u ≠ x ∧ Directions.code (u-x) ∈ outerBall (codes P) q t d := by
  have hh := norm_sub_le_norm_sub_add_norm_sub u w y
  exact shift_long H.geo H.pack H.center H.xp hu H.far H.code
    (by rw [sub_self,norm_zero]; linarith [(H.near_w hw).2,H.width,H.pos])

theorem Scene.local_size (hw : w = y ∨ w = s y) :
    (P.filter fun u => ‖u-w‖ ≤ 2 * t d).card ≤ a := by
  refine le_trans ?_ (little_card H.low H.geo.two)
  let V := P.filter fun u => ‖u-w‖ ≤ 2 * t d
  have hs : V ⊆ P := filter_subset _ _
  have hn : x ∉ V := fun hx => (H.visible hw H.xp (mem_filter.mp hx).2).1 rfl
  exact card_le_card_of_injOn (fan x)
    (fun u hu => (H.visible hw (hs hu) (mem_filter.mp hu).2).2)
    (H.geo.general.fan_injective H.xp hs hn)

theorem Scene.frame (hw : w = y ∨ w = s y) (hz : z ∈ neighbors P t R d x)
    (he : fan x z = fan (s x) w) :
    Frame P (s x) x w z := by
  have hwp := (H.near_w hw).1
  have hzp := (mem_neighbors.mp hz).1
  have hzx : z ≠ x := fun h => not_own P t H.geo.radius d x (h ▸ hz)
  have hxw : w ≠ x := (H.visible hw hwp (by simp; linarith [H.pos])).1
  have hzs := (H.move_z hz).1
  refine ⟨H.xm,H.xp,hwp,hzp,H.ne.symm,(H.move_w hw).1.symm,hzs.symm,hxw.symm,
    hzx.symm,?_⟩
  intro hwz
  rw [hwz,fan,fan,code_sub_swap z x,code_sub_swap z (s x)] at he
  exact H.geo.general.turn_ne hzp H.xp H.xm hzx hzs H.ne
    ((code_eq_iff_det (sub_ne_zero.mpr hzx.symm) (sub_ne_zero.mpr hzs.symm)).mp he)

theorem Scene.midpoint (hw : w = y ∨ w = s y) (hz : ‖z-w‖ ≤ t d) :
    s x + x ≠ w + z := by
  intro he
  have h₁ := (H.near_w hw).2
  have h₂ := norm_sub_le_norm_sub_add_norm_sub z w y
  have hh : 2*‖y-x‖ ≤ ‖w-y‖ + ‖z-y‖ + ‖s x-x‖ := by
    have hid : (2:ℂ)*(y-x) = (s x-x)-((w-y)+(z-y)) := by
      linear_combination -he
    have hn := norm_sub_le (s x-x) ((w-y)+(z-y))
    rw [← hid,norm_mul] at hn
    norm_num at hn
    linarith [norm_add_le (w-y) (z-y)]
  linarith [H.left_move,H.far,H.width,H.tiny,H.pos]

end Directions.BandGap.Sift
