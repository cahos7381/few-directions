/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FamilyMatch

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {x y z u v : ℂ} {F G : PlaneMap}
  {A B A' B' : Finset ℝ} {a b q t : ℝ} {m n r s i j l : ℕ}

namespace FamilyKey

theorem rows_member (m n : ℕ) (hi : i < r) :
    spoke (i:ℝ) ∈ rowModel r m n :=
  outer_mem _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)

theorem heavy_nongeneral (hA : Pos A) (ha : 2 ≤ A.card) (Q : Finset ℂ) :
    ¬ General ((Critical.model A Q).erase 0) := by
  obtain ⟨a,ha,b,hb,he⟩ := one_lt_card.mp ha
  have pa := hA _ ha
  have pb := hA _ hb
  have h₁ := arm_mem Q ha
  have h₂ := arm_mem Q hb
  have hn : a • (1:ℂ) ≠ 0 := smul_ne_zero pa.ne' one_ne_zero
  have hn' : b • (1:ℂ) ≠ 0 := smul_ne_zero pb.ne' one_ne_zero
  intro hg
  apply hg.turn_ne (mem_erase.mpr ⟨hn,h₁⟩) (mem_erase.mpr ⟨hn',h₂⟩)
    (mem_erase.mpr ⟨neg_ne_zero.mpr hn,neg_doubled h₁⟩)
  · exact fun e => he ((smul_left_inj one_ne_zero).mp e)
  · intro e
    have hh := congrArg Complex.re e
    simp at hh
    linarith
  · intro e
    have hh := congrArg Complex.re e
    simp at hh
    linarith
  simp [Directions.turn,det]

theorem rows_nongeneral (hb : 3 ≤ r ∨ 2 ≤ m+n) :
    ¬General ((rowModel r m n).erase 0) := by
  rcases hb with hr|hm
  · intro hg
    have h (i : ℕ) (hi : i < r) : spoke (i:ℝ) ∈ (rowModel r m n).erase 0 :=
      mem_erase.mpr ⟨spoke_ne _,rows_member _ _ hi⟩
    apply hg.turn_ne (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega))
    all_goals norm_num [Directions.turn,det,spoke,Complex.ext_iff]
  exact heavy_nongeneral (Pos.halves _ _) (by rw [halves_card];exact hm) _

theorem Match.no_polygon (h : Match P (insert 0 (roots (2*s))) F) (hs : 2 ≤ s)
    (hg : ¬General (P.erase 0)) : False := by
  have hp := polygon_model hs
  have hb : Balanced (insert 0 (roots (2*s))) 0 := (polygon s hs).balanced
  have hh := ((polygon_iff_erase hp.critical hb).mp hp).image_affine F.symm
  rw [image_erase F.symm.injective,h.symm.image,h.symm.zero] at hh
  exact hg hh

theorem axes_case (hx : x ∈ axesModel A B) : x.re = 0 ∨ x.im = 0 := by
  rcases mem_model.mp hx with rfl|⟨a,_,rfl⟩|⟨a,_,rfl⟩|hx|hx
  · simp
  · simp
  · simp
  · obtain ⟨b,_,rfl⟩ := mem_shaft.mp hx
    simp
  obtain ⟨b,_,he⟩ := mem_shaft.mp hx
  rw [neg_eq_iff_eq_neg.mp he]
  simp

theorem axes_no_three (hx : x ∈ axesModel A B) (hy : y ∈ axesModel A B)
    (hz : z ∈ axesModel A B) (h₁ : det x y ≠ 0) (h₂ : det x z ≠ 0) (h₃ : det y z ≠ 0) :
    False := by
  rcases axes_case hx with hx|hx <;> rcases axes_case hy with hy|hy <;>
    rcases axes_case hz with hz|hz <;>
      simp [det,hx,hy,hz] at h₁ h₂ h₃

theorem rows_no_axes (h : Match (rowModel r m n) (axesModel A B) F)
    (hr : 2 ≤ r) (hb : 3 ≤ r ∨ 2 ≤ m+n) : False := by
  have hx := rows_member m n (show 0 < r by omega)
  have hy := rows_member m n (show 1 < r by omega)
  have h₁ : det (F (spoke (0:ℕ))) (F (spoke (1:ℕ))) ≠ 0 := by
    rw [h.det_eq]
    exact mul_ne_zero (by norm_num [spoke,det]) h.det_ne
  rcases hb with hr|hm
  · have hz := rows_member m n (show 2 < r by omega)
    apply axes_no_three (h.mem hx) (h.mem hy) (h.mem hz) h₁
    all_goals
      rw [h.det_eq]
      exact mul_ne_zero (by norm_num [spoke,det]) h.det_ne
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (halves m n).card by rw [halves_card];omega)
  have hz := arm_mem (row r) ha
  have hn := (Pos.halves m n _ ha).ne'
  apply axes_no_three (h.mem hx) (h.mem hy) (h.mem hz) h₁
  all_goals
    rw [h.det_eq]
    exact mul_ne_zero (by simp [spoke,det,hn]) h.det_ne

end FamilyKey

end Directions.Critical
