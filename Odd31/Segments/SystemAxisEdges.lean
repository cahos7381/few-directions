/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemPool

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Primitive axis segments and their pairwise contact inequalities. -/

namespace System

open Complex

def X (x : ℝ) : ℂ := ⟨x,0⟩
def Y (y : ℝ) : ℂ := ⟨0,y⟩

theorem X_smul (x : ℝ) : X x = x • (1:ℂ) := by apply Complex.ext <;> simp [X]
theorem Y_smul (y : ℝ) : Y y = y • I := by apply Complex.ext <;> simp [Y]
theorem X_zero : X 0 = 0 := rfl

variable {P : Finset ℂ} {x y u v a : ℝ} {H : Finset ℂ} {A B : Finset ℝ} {e f : Edge}

theorem X_mem (H : Finset ℂ) (hx : Middle A x) : X x ∈ model A H := by
  rcases hx with rfl|hx|hx
  · exact origin_model _ _
  · rw [X_smul];exact arm_mem _ hx
  have h := neg_doubled (arm_mem H hx)
  rw [neg_smul,neg_neg,←X_smul] at h
  exact h

theorem Y_mem (A : Finset ℝ) (hy : y ∈ B) : Y y ∈ axesModel A B :=
  outer_mem A (mem_shaft.mpr ⟨_,hy,Y_smul _⟩)

theorem axes_primitive (hb : ∀ v ∈ B, 1 ≤ v) (hx : Middle A x)
    (hy : y ∈ B) (hxy : x=0 → y=1) : Primitive (axesModel A B) (X x,Y y) := by
  have hu : 0 < y := lt_of_lt_of_le zero_lt_one (hb y hy)
  refine ⟨X_mem _ hx,Y_mem _ hy,fun he => hu.ne (congrArg Complex.im he),?_⟩
  intro z hz
  change z ∉ openSegment ℝ (X x) (Y y)
  rw [openSegment_eq_image']
  rintro ⟨t,⟨ht,ht'⟩,rfl⟩
  change X x+t • (Y y-X x) ∈ axesModel A B at hz
  have hi : (X x+t • (Y y-X x)).im = t*y := by simp [X,Y]
  have hr : (X x+t • (Y y-X x)).re = (1-t)*x := by simp [X,Y];ring
  have hp := mul_pos ht hu
  rcases model_cases hz with ⟨c,_,he⟩|h|h
  · rw [he] at hi
    simp only [Complex.smul_im,one_im,smul_eq_mul,mul_zero] at hi
    exact hp.ne hi
  · obtain ⟨b,hb',he⟩ := mem_shaft.mp h
    rw [he] at hr hi
    simp only [Complex.smul_im,Complex.smul_re,I_re,I_im,smul_eq_mul,mul_zero,mul_one] at hr hi
    have hh := hxy ((mul_eq_zero.mp hr.symm).resolve_left (sub_pos.mpr ht').ne')
    rw [hh,mul_one] at hi
    exact ht'.not_ge (hi ▸ hb _ hb')
  obtain ⟨b,hb',he⟩ := mem_shaft.mp h
  have hh := congrArg Complex.im he
  simp only [Complex.neg_im,hi,Complex.smul_im,I_im,smul_eq_mul,mul_one] at hh
  linarith [hb _ hb']

/-- One star starts at height one. The other two are based at the nearest
horizontal points and meet the positive vertical axis. -/
def AxisEdge (a : ℝ) (e : Edge) : Prop :=
  ∃ x y : ℝ, 1 ≤ y ∧ (x=0 ∨ a ≤ |x|) ∧ (y=1 ∨ |x|=a) ∧ e=(X x,Y y)

theorem axis_contact (hx : 1 ≤ y) (hu : y ≤ v) (ha : x=0 ∨ a ≤ |x|)
    (hb : v=1 ∨ |u|=a) : Meets (X x,Y y) (X u,Y v) := by
  have he : 0 ≤ x*(x-u) ∨ y=v := by
    rcases ha with rfl|ha
    · left;simp
    rcases hb with rfl|hb
    · exact Or.inr (hu.antisymm hx)
    have hs := sq_le_sq.mpr (hb.le.trans ha)
    left
    nlinarith [sq_nonneg (x-u)]
  rw [meets_iff]
  have h₁ : turn (X x) (Y y) (X u) = y*(x-u) := by simp [turn,X,Y,det];ring
  have h₂ : turn (X x) (Y y) (Y v) = x*(y-v) := by simp [turn,X,Y,det];ring
  change turn (X x) (Y y) (X u)*turn (X x) (Y y) (Y v) ≤ 0
  rw [h₁,h₂,show y*(x-u)*(x*(y-v))=y*(x*(x-u))*(y-v) by ring]
  rcases he with he|he
  · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) he) (sub_nonpos.mpr hu)
  rw [he,sub_self,mul_zero]

theorem axis_compatible (a : ℝ) : ∀ e, AxisEdge a e → ∀ f, AxisEdge a f → Compatible e f := by
  rintro _ ⟨x,y,hy,hx,he,rfl⟩ _ ⟨u,v,hv,hu,hf,rfl⟩
  rcases le_total y v with h|h
  · exact Or.inl (axis_contact hy h hx hf)
  exact Or.inr (axis_contact hv h hu he)

theorem axis_horizontal (a : ℝ) {z : ℂ} (hz : z.im=0) :
    ∀ f, AxisEdge a f → Compatible (0,z) f := by
  rintro _ ⟨x,y,hy,_,_,rfl⟩
  exact Or.inl (meets_horizontal rfl hz le_rfl (zero_le_one.trans hy))

end System


end Directions.Critical
