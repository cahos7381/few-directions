module

public import Directions.Margin.Sift27Shift

/-!
# Local geometry for a pair of marked endpoints in one small group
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

structure Scene (P A T : Finset ℂ) (a : ℕ) (q R B : ℝ)
    (s : ℂ → ℂ) (r t : ℂ → ℝ) (Y : ℂ → Finset ℂ) (d x y : ℂ) : Prop where
  geo : Geometry P a q R B
  pack : Packing (codes P) T a q t
  rows : Rows P A a q R s r Y
  center : d ∈ T
  low : little (codes P) a q t d
  left : x ∈ A
  right : y ∈ A
  link : (x,y) ∈ links P A r t R d

variable (H : Scene P A T a q R B s r t Y d x y)
include H

theorem Scene.one : t d ≤ 1 := (H.pack.small _ H.center).trans H.geo.one
theorem Scene.pos : 0 < t d := H.pack.pos _ H.center
theorem Scene.tiny : 64 * t d ≤ R := by linarith [H.pack.small _ H.center,H.geo.tiny]
theorem Scene.width : (t d)^2 ≤ t d := by nlinarith [H.one,H.pos]
theorem Scene.far : R/2 < ‖y-x‖ := (mem_neighbors.mp (links_row H.link)).2.1
theorem Scene.code : Directions.code (y-x) ∈ innerBall (codes P) t d :=
  (mem_neighbors.mp (links_row H.link)).2.2
theorem Scene.xm : s x ∈ P := (mem_sdiff.mp (H.rows.row x H.left).mate).1
theorem Scene.ym : s y ∈ P := (mem_sdiff.mp (H.rows.row y H.right).mate).1
theorem Scene.xp : x ∈ P := H.rows.sub H.left
theorem Scene.yp : y ∈ P := H.rows.sub H.right
theorem Scene.ne : x ≠ s x := fun he =>
  (mem_sdiff.mp (H.rows.row x H.left).mate).2 (he ▸ H.left)

theorem Scene.left_move : ‖s x-x‖ ≤ (t d)^2 := by
  have h := H.rows.row x H.left
  have hw := mul_le_mul (pow_le_pow_left₀ h.pos.le (links_admit H.link H.left) 2)
    H.geo.unit H.geo.radius.le (sq_nonneg _)
  linarith [h.near, sq_nonneg (t d)]

theorem Scene.right_move : ‖s y-y‖ ≤ (t d)^2 := by
  have h := H.rows.row y H.right
  have hw := mul_le_mul (pow_le_pow_left₀ h.pos.le (links_admit (links_swap H.link) H.right) 2)
    H.geo.unit H.geo.radius.le (sq_nonneg _)
  linarith [h.near, sq_nonneg (t d)]

theorem Scene.near_w (hw : w = y ∨ w = s y) : w ∈ P ∧ ‖w-y‖ ≤ (t d)^2 := by
  rcases hw with rfl|rfl
  · exact ⟨H.yp,by simpa using sq_nonneg (t d)⟩
  · exact ⟨H.ym,H.right_move⟩

theorem Scene.move_w (hw : w = y ∨ w = s y) :
    w ≠ s x ∧ Directions.code (w-s x) ∈ outerBall (codes P) q t d := by
  obtain ⟨hwp,hm⟩ := H.near_w hw
  exact shift_long H.geo H.pack H.center H.xm hwp H.far H.code
    (by linarith [H.left_move,H.width,H.pos])

theorem Scene.move_z (hz : z ∈ neighbors P t R d x) :
    z ≠ s x ∧ Directions.code (z-s x) ∈ outerBall (codes P) q t d := by
  obtain ⟨hzp,hl,hc⟩ := mem_neighbors.mp hz
  exact shift_long H.geo H.pack H.center H.xm hzp hl hc
    (by rw [sub_self,norm_zero]; linarith [H.left_move,H.width,H.pos])

end Directions.BandGap.Sift
