/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Determinant tests for the open segment and contact with a supporting line. -/

namespace System

variable {P : Finset ℂ} {e f : Edge} {x y z : ℂ} {a b : ℝ}

def perp (x : ℂ) : ℂ := ⟨-x.im,x.re⟩

theorem factor (x y : ℂ) (t : ℝ) :
    det (x+t • (y-x)-x) (perp (x+t • (y-x)-y)) =
      (t*(t-1)) * Complex.normSq (y-x) := by
  simp only [perp,det,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem between (hxy : x ≠ y) :
    z ∈ openSegment ℝ x y ↔
      turn x y z = 0 ∧ det (z-x) (perp (z-y)) < 0 := by
  have hp := Complex.normSq_pos.mpr (sub_ne_zero.mpr hxy.symm)
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨t,⟨ht,hu⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [turn,add_sub_cancel_left,det_smul_right,det_self,mul_zero]
    rw [factor]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr hu)) hp
  rintro ⟨ht,hn⟩
  have hz : z-x ≠ 0 := by
    intro he
    rw [he] at hn
    simp [det] at hn
  have hy := sub_ne_zero.mpr hxy.symm
  obtain ⟨t,he⟩ := (code_eq_iff hz hy).mp ((code_eq_iff_det hy hz).mpr ht).symm
  have hu : x+t • (y-x) = z := by rw [he,add_sub_cancel]
  refine ⟨t,?_,hu⟩
  rw [←hu,factor] at hn
  rcases mul_neg_iff.mp (neg_of_mul_neg_left hn hp.le) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨h₁,sub_neg.mp h₂⟩
  linarith

private theorem interpolation :
    (∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ (1-t)*a+t*b=0) ↔ a*b ≤ 0 := by
  constructor
  · rintro ⟨t,⟨h₁,h₂⟩,he⟩
    by_contra! hn
    have ht := sub_nonneg.mpr h₂
    rcases mul_pos_iff.mp hn with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rcases h₁.eq_or_lt with h|h
      · simp [←h,ha.ne'] at he
      exact (add_pos_of_nonneg_of_pos (mul_nonneg ht ha.le) (mul_pos h hb)).ne' he
    rcases h₁.eq_or_lt with h|h
    · simp [←h,ha.ne] at he
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht ha.le)
      (mul_neg_of_pos_of_neg h hb)).ne he
  intro h
  rcases eq_or_ne a 0 with rfl|ha
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by ring⟩
  rcases eq_or_ne b 0 with rfl|hb
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by ring⟩
  rcases mul_nonpos_iff.mp h with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · have he : 0 < a-b := sub_pos.mpr (lt_of_le_of_lt hv (hu.lt_of_ne ha.symm))
    refine ⟨a/(a-b),⟨div_nonneg hu he.le,(div_le_iff₀ he).mpr (by linarith)⟩,?_⟩
    field_simp
    ring
  have he : 0 < b-a := sub_pos.mpr (lt_of_le_of_lt hu (hv.lt_of_ne hb.symm))
  refine ⟨-a/(b-a),⟨div_nonneg (neg_nonneg.mpr hu) he.le,(div_le_iff₀ he).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

theorem meets_iff :
    Meets e f ↔ turn e.1 e.2 f.1 * turn e.1 e.2 f.2 ≤ 0 := by
  rw [Meets,segment_eq_image',←interpolation]
  have he (t : ℝ) : turn e.1 e.2 (f.1+t • (f.2-f.1)) =
      (1-t)*turn e.1 e.2 f.1+t*turn e.1 e.2 f.2 := by
    simp only [turn,det_sub_right,det_add_right,det_smul_right]
    ring
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hh⟩
    exact ⟨t,ht,(he t).symm.trans hh⟩
  rintro ⟨t,ht,hh⟩
  exact ⟨_,⟨t,ht,rfl⟩,(he t).trans hh⟩

end System


end Directions.Critical
