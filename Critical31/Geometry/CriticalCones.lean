/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFourModels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Consecutive rays specified by ordinary positive cones. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

def SingleAt (P : Finset ℂ) (o p : ℂ) := rayPts P o (p-o) = {p}

def EmptyCone (P : Finset ℂ) (o p q : ℂ) :=
  ∀ z ∈ P, ∀ a b : ℝ, 0 < a → 0 < b → z-o ≠ a • (p-o) + b • (q-o)

structure FourOnLine (P : Finset ℂ) (o p q u v : ℂ) : Prop where
  off : turn p q o ≠ 0
  first : q ∈ openSegment ℝ p u
  second : u ∈ openSegment ℝ q v
  hp : SingleAt P o p
  hq : SingleAt P o q
  hu : SingleAt P o u
  hv : SingleAt P o v
  pq : EmptyCone P o p q
  qu : EmptyCone P o q u
  uv : EmptyCone P o u v

theorem SingleAt.image (h : SingleAt P o p) (F : PlaneMap) :
    SingleAt (P.image F) (F o) (F p) := by
  rw [SingleAt,affine_sub,image_ray,h,image_singleton]

theorem SingleAt.chart (h : SingleAt P 0 (spoke x)) : SingleRay P x := by
  rw [SingleAt,sub_zero] at h
  have hm : spoke x ∈ P := (mem_rayPts.mp (show spoke x ∈ rayPts P 0 (spoke x)
      by rw [h];exact mem_singleton_self _)).1
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr ((mem_radii (spoke_ne _)).mpr
      ⟨zero_lt_one,by rw [one_smul];exact hm⟩)
  rw [upper,radii_card P (spoke_ne _),h,card_singleton,card_singleton]

theorem EmptyCone.image (h : EmptyCone P o p q) (F : PlaneMap) :
    EmptyCone (P.image F) (F o) (F p) (F q) := by
  intro z hz a b ha hb he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  apply h _ hw a b ha hb
  apply F.linear.injective
  rw [map_add,map_smul,map_smul,←affine_sub,←affine_sub,←affine_sub]
  exact he

theorem EmptyCone.chart (h : EmptyCone P 0 (spoke x) (spoke y))
    (ho : Balanced P 0) (hx : SingleRay P x) (hy : SingleRay P y) (hl : x < y) :
    Adjacent P x y := by
  refine ⟨hx.spoke_mem,hy.spoke_mem,hl,?_⟩
  intro t ht ht'
  by_contra! hu
  obtain ⟨a,ha⟩ := upper_exists ho ht
  have hp := upper_pos ha
  have hn := sub_pos.mpr hl
  apply h _ (upper_mem ha) (a*(y-t)/(y-x)) (a*(t-x)/(y-x))
    (div_pos (mul_pos hp (sub_pos.mpr hu)) hn)
    (div_pos (mul_pos hp (sub_pos.mpr ht')) hn)
  apply Complex.ext <;> simp only [spoke,sub_zero,smul_re,smul_im,add_re,add_im,smul_eq_mul] <;>
    field_simp <;> ring

theorem FourOnLine.coordinates (h : FourOnLine P o p q u v) :
    ∃ (F : PlaneMap) (c d : ℝ), F o = 0 ∧ F p = spoke 0 ∧ F q = spoke 1 ∧
      F u = spoke c ∧ F v = spoke d ∧ 1 < c ∧ c < d := by
  have hn : (q-p).re * (p-o).im - (p-o).re * (q-p).im ≠ 0 := by
    have hh := h.off
    simp only [turn,det,sub_re,sub_im] at hh ⊢
    intro he
    apply hh
    linarith
  let L := changeAxes (q-p).re (p-o).re (q-p).im (p-o).im o.re o.im hn
  have hz : L.symm o = 0 := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L])
  have hp : L.symm p = spoke 0 := L.symm_apply_eq.mpr (by apply Complex.ext <;> simp [L,spoke])
  have hq : L.symm q = spoke 1 := L.symm_apply_eq.mpr (by
    apply Complex.ext <;> simp [L,spoke])
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := affine_segment L.symm h.first
  obtain ⟨s,t,hs,ht,h₃,h₄⟩ := affine_segment L.symm h.second
  rw [hp,hq] at h₂
  rw [hq] at h₄
  have h₂x := congrArg Complex.re h₂
  have h₂y := congrArg Complex.im h₂
  have h₄x := congrArg Complex.re h₄
  have h₄y := congrArg Complex.im h₄
  simp [spoke] at h₂x h₂y h₄x h₄y
  have h₅ : (L.symm u).im = 1 := by apply mul_left_cancel₀ hb.ne';linarith
  have h₆ : (L.symm v).im = 1 := by apply mul_left_cancel₀ ht.ne';linarith
  have h₇ : 1 < (L.symm u).re := by apply lt_of_mul_lt_mul_left _ hb.le;linarith
  have h₈ : (L.symm u).re < (L.symm v).re := by
    apply lt_of_mul_lt_mul_left _ ht.le
    nlinarith [mul_pos hs (sub_pos.mpr h₇)]
  exact ⟨L.symm,_,_,hz,hp,hq,Complex.ext rfl h₅,Complex.ext rfl h₆,h₇,h₈⟩

end Directions.Critical
