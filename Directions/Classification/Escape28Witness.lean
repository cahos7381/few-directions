module

public import Directions.Classification.Escape28Moves

/-!
# A long repeated label produces an entry of the small-window codebook
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28
open Sift Wiring.Sectors

variable {P T : Finset ℂ} {q t : ℝ} {K : ℕ} {x y z d : ℂ}
variable {s : ℂ → ℂ} {Q : Finset Five}

structure Witness (P : Finset ℂ) (q t : ℝ) (d x y z : ℂ) (s : ℂ → ℂ) : Prop where
  regular : General P
  size : Size q t
  left : x ∈ P
  right : y ∈ P
  extra : z ∈ P
  mate : s x ∈ P
  distinct : x ≠ s x
  close : ‖s x-x‖ ≤ t^2
  first : q ≤ ‖z-x‖
  second : q ≤ ‖y-s x‖
  label : fan x z ∈ node (codes P) t d
  same : fan x z = fan (s x) y

namespace Witness

variable (w : Witness P q t d x y z s)
include w

theorem side_y :
    y ≠ x ∧ code (y-x) ∈ node (codes P) (t/q^2) d := by
  apply w.size.long (show fan (s x) y ∈ node (codes P) t d from w.same ▸ w.label)
    w.right w.left w.second
  rw [show y-x-(y-s x) = s x-x by ring]
  linarith [w.close,w.size.short,w.size.start]

theorem side_z :
    z ≠ s x ∧ code (z-s x) ∈ node (codes P) (t/q^2) d := by
  apply w.size.long (show code (z-x) ∈ node (codes P) t d from w.label)
    w.extra w.mate w.first
  rw [show z-s x-(z-x) = x-s x by ring,norm_sub_rev]
  linarith [w.close,w.size.short,w.size.start]

theorem frame : Frame P x (s x) y z := by
  have hz := (sub_ne_zero.mp (norm_pos_iff.mp (w.size.pos.trans_le w.first)))
  have hy := (sub_ne_zero.mp (norm_pos_iff.mp (w.size.pos.trans_le w.second)))
  refine ⟨w.left,w.mate,w.right,w.extra,w.distinct,w.side_y.1.symm,
    hz.symm,hy.symm,w.side_z.1.symm,?_⟩
  intro he
  have hc := w.same
  rw [he,fan,fan,code_sub_swap z x,code_sub_swap z (s x)] at hc
  exact w.regular.turn_ne w.extra w.left w.mate hz w.side_z.1 w.distinct
    ((code_eq_iff_det (sub_ne_zero.mpr hz.symm) (sub_ne_zero.mpr w.side_z.1.symm)).mp hc)

theorem parallel : det (z-x) (y-s x) = 0 :=
  (code_eq_iff_det (sub_ne_zero.mpr w.frame.xz.symm)
    (sub_ne_zero.mpr w.frame.uy.symm)).mp w.same

theorem relative (hfar : t < ‖z-y‖) : code (z-y) ∈ node (codes P) (t/q^2) d := by
  let u := (z-x) - (y-s x)
  have hsmall : ‖z-y-u‖ ≤ t^2 := by
    rw [show z-y-u=x-s x by unfold u; ring,norm_sub_rev]
    exact w.close
  have hlen : t/2 < ‖u‖ := by
    linarith [w.size.short,norm_le_norm_sub_add (z-y) u]
  have hp := w.size.start
  have hu : 0 < ‖u‖ := by linarith
  have hc : code u = code (z-x) := by
    apply Eq.symm
    apply (code_eq_iff_det (sub_ne_zero.mpr w.frame.xz.symm) (norm_pos_iff.mp hu)).mpr
    unfold u
    rw [det_diff,det_vanish,w.parallel,sub_zero]
  have hd : code u ∈ node (codes P) t d := hc.symm ▸ w.label
  refine (w.size.move hd w.extra w.right hu ?_).2
  have hq : 8*q^2 ≤ 1 := by nlinarith [w.size.pos,w.size.small]
  linarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4*q^2),
    mul_le_mul_of_nonneg_right hq (sq_nonneg t),mul_lt_mul_of_pos_left hlen hp]

theorem corner :
    corners (s x) x y z ∈ words (node (codes P) (t/q^2) d) := by
  apply corners_mem _ w.side_y.2 w.side_z.2 (w.size.enlarge w.label)
  exact w.size.enlarge (show fan (s x) y ∈ node (codes P) t d from w.same ▸ w.label)

theorem far (hfar : t < ‖z-y‖) :
    word x (s x) y z ∈ words (node (codes P) (t/q^2) d) := by
  exact mem_product.mpr ⟨w.size.enlarge w.label,mem_product.mpr ⟨w.side_y.2,
    mem_product.mpr ⟨w.relative hfar,mem_product.mpr ⟨w.side_z.2,
      w.size.enlarge (show fan (s x) y ∈ node (codes P) t d from w.same ▸ w.label)⟩⟩⟩⟩

theorem enter (hQ : words (node (codes P) (t/q^2) d) ⊆ Q)
    (hk : (node (codes P) (t/q^2) d).card ≤ K) :
    (x,y) ∈ frames P Q s ∪ nearby P Q s K := by
  rcases lt_or_ge t ‖z-y‖ with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨w.left,w.right⟩,
      z,w.frame,hQ (w.far h)⟩)
  · have hf := w.frame
    have hf' : Frame P (s x) x y z :=
      ⟨hf.move,hf.left,hf.right,hf.extra,hf.xu.symm,hf.uy,hf.uz,hf.xy,hf.xz,hf.yz⟩
    have hal : Align (s x) x y z := (code_eq_iff_det (sub_ne_zero.mpr hf.uy.symm)
      (sub_ne_zero.mpr hf.xz.symm)).mp w.same.symm
    have hmid : s x+x ≠ y+z := by
      intro he
      have h₁ : 2*‖z-x‖ ≤ ‖s x-x‖ + ‖z-y‖ := by
        have hid : (2:ℂ)*(z-x) = (s x-x)+(z-y) := by linear_combination -he
        have hn := norm_add_le (s x-x) (z-y)
        rw [← hid,norm_mul] at hn
        norm_num at hn
        exact hn
      linarith [w.first,w.close,w.size.short,w.size.tiny,w.size.start]
    apply mem_union_right
    apply nearby_intro hf' hal hmid (hQ w.corner) w.right (r := t) h
    · rw [sub_self,norm_zero]; exact w.size.start.le
    · have hsub : (P.filter fun u => ‖u-y‖ ≤ t) ⊆ (P.filter fun u => ‖u-z‖ ≤ 2*t) := by
        intro u hu
        obtain ⟨hu,hl⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨hu,?_⟩
        rw [norm_sub_rev] at h
        linarith [norm_sub_le_norm_sub_add_norm_sub u y z]
      exact (card_le_card hsub).trans ((w.size.mass w.regular w.label w.left w.first).trans hk)

end Witness

end Directions.BandGap.Escape28
