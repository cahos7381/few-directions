module

public import Directions.Margin.Sift27Compare

/-!
# Dichotomy for every repeated row label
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

theorem Scene.close_case (hw : w = y ∨ w = s y) (hz : z ∈ neighbors P t R d x)
    (he : fan x z = fan (s x) w) (hclose : ‖z-w‖ ≤ t d) :
    (x,y) ∈ nearby P (book P T a q t) s a := by
  have hf := H.frame hw hz he
  have hal : Align (s x) x w z :=
    (code_eq_iff_det (sub_ne_zero.mpr hf.xy.symm) (sub_ne_zero.mpr hf.uz.symm)).mp he.symm
  have h₁ := (H.move_w hw).2
  have h₂ := (H.visible hw hf.right (by simp; linarith [H.pos])).2
  have h₃ := (H.move_z hz).2
  have h₄ := H.pack.inner_outer H.geo.positive H.geo.one H.center (mem_neighbors.mp hz).2.2
  have hQ := in_book H.low H.center (corners_mem h₁ h₂ h₃ h₄)
  have hyw : ‖y-w‖ ≤ 2*t d := by
    rw [norm_sub_rev]; linarith [(H.near_w hw).2,H.width,H.pos]
  exact nearby_intro hf hal (H.midpoint hw hclose) hQ H.yp
    (by linarith [H.pos] : ‖z-w‖ ≤ 2*t d) hyw (H.local_size hw)

theorem Scene.relative (hw : w = y ∨ w = s y) (hz : z ∈ neighbors P t R d x)
    (he : fan x z = fan (s x) w) (hfar : t d < ‖z-w‖) :
    z ≠ y ∧ Directions.code (z-y) ∈ outerBall (codes P) q t d := by
  let u := (z-x) - (w-s x)
  have hf := H.frame hw hz he
  have hq : 64*q ≤ 1 := H.geo.tiny.trans H.geo.unit
  have ht : 64*t d ≤ 1 := H.tiny.trans H.geo.unit
  have hsmall : 64 * (t d)^2 ≤ t d := by
    linarith [mul_le_mul_of_nonneg_right ht H.pos.le]
  have hlen : t d/2 < ‖u‖ := by
    have htr := norm_sub_le u (s x-x)
    rw [show u-(s x-x)=z-w by unfold u; ring] at htr
    linarith [H.left_move,H.pos]
  have hne : u ≠ 0 := norm_pos_iff.mp (by linarith [H.pos])
  have hdet : det (z-x) (w-s x) = 0 :=
    (code_eq_iff_det (sub_ne_zero.mpr hf.uz.symm) (sub_ne_zero.mpr hf.xy.symm)).mp he
  have hu : Directions.code u = Directions.code (z-x) := by
    apply Eq.symm
    apply (code_eq_iff_det (sub_ne_zero.mpr hf.uz.symm) hne).mpr
    rw [show u = _ from rfl,det_diff,det_vanish,hdet,sub_zero]
  have hdist : ‖z-y-u‖ ≤ 2*(t d)^2 := by
    rw [show z-y-u=(w-y)-(s x-x) by unfold u; ring]
    exact (norm_sub_le _ _).trans (by linarith [(H.near_w hw).2,H.left_move])
  refine label_shift H.geo H.pack H.center H.yp hf.extra hne ?_ ?_
  · rw [hu]; exact (mem_neighbors.mp hz).2.2
  · linarith [mul_le_mul_of_nonneg_left hdist H.geo.positive.le,
      mul_le_mul_of_nonneg_right hq (sq_nonneg (t d)),
      mul_lt_mul_of_pos_left hlen H.pos,sq_nonneg (t d)]

theorem Scene.far_case (hw : w = y ∨ w = s y) (hz : z ∈ neighbors P t R d x)
    (he : fan x z = fan (s x) w) (hfar : t d < ‖z-w‖) :
    (x,y) ∈ frames P (book P T a q t) s := by
  obtain ⟨hne,hc⟩ := H.relative hw hz he hfar
  have hf := H.frame hw hz he
  have hw' := H.move_w (w:=y) (Or.inl rfl)
  have hxy : x ≠ y := by
    intro hxy
    have h₁ := H.far
    rw [hxy,sub_self,norm_zero] at h₁
    linarith [H.geo.radius]
  have h₁ := H.pack.inner_outer H.geo.positive H.geo.one H.center (mem_neighbors.mp hz).2.2
  have h₂ := H.pack.inner_outer H.geo.positive H.geo.one H.center H.code
  have h₃ := (H.move_z hz).2
  have hframe : Frame P x (s x) y z :=
    ⟨H.xp,H.xm,H.yp,hf.extra,H.ne,hxy,hf.uz,hw'.1.symm,hf.xz,hne.symm⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨H.xp,H.yp⟩,z,hframe,
    in_book H.low H.center ?_⟩
  exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,mem_product.mpr ⟨hc,
    mem_product.mpr ⟨h₃,hw'.2⟩⟩⟩⟩

end Directions.BandGap.Sift
