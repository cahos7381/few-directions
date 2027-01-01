/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemAxisEdges

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Two families of primitive representatives in a three-row model. -/

namespace System

namespace Rows

open Complex

variable {P : Finset ℂ} {x y k l s : ℝ} {r m n i : ℕ} {e f : Edge} {z : ℂ}

def top (x k : ℝ) : ℂ := ⟨-k*x,1-k⟩
def bottom (s y l : ℝ) : ℂ := ⟨-s+l*y,-1+l⟩

def Upper (s : ℝ) (e : Edge) : Prop :=
  ∃ x k : ℝ, 1 ≤ k ∧ 2*x ≤ s ∧ e = (spoke 0,top x k)

def Lower (s : ℝ) (e : Edge) : Prop :=
  ∃ y l : ℝ, 1 ≤ l ∧ s ≤ 2*y ∧ e = (-spoke s,bottom s y l)

def Choice (s : ℝ) (P : Finset ℂ) (e : Edge) : Prop :=
  e.2 ∈ P ∧ (Upper s e ∨ Lower s e)

theorem contact (hk : 1 ≤ k) (hx : 2*x ≤ s) (hl : 1 ≤ l) (hy : s ≤ 2*y) :
    Compatible (spoke 0,top x k) (-spoke s,bottom s y l) := by
  have hk' : 0 ≤ k := by linarith
  have hl' : 0 ≤ l := by linarith
  have hxy : 0 ≤ y-x := by linarith
  rcases le_total s (x+y) with h|h
  · left
    rw [meets_iff]
    have ha : turn (spoke 0) (top x k) (-spoke s) = k*(2*x-s) := by
      simp [turn,det,top,spoke];ring
    have hb : turn (spoke 0) (top x k) (bottom s y l) = k*(x+y-s+(l-1)*(y-x)) := by
      simp [turn,det,top,bottom,spoke];ring
    simp only [ha,hb]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk' (sub_nonpos.mpr hx))
      (mul_nonneg hk' (add_nonneg (sub_nonneg.mpr h) (mul_nonneg (sub_nonneg.mpr hl) hxy)))
  right
  rw [meets_iff]
  have ha : turn (-spoke s) (bottom s y l) (spoke 0) = l*(2*y-s) := by
    simp [turn,det,bottom,spoke];ring
  have hb : turn (-spoke s) (bottom s y l) (top x k) = l*(x+y-s-(k-1)*(y-x)) := by
    simp [turn,det,top,bottom,spoke];ring
  simp only [ha,hb]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hl' (sub_nonneg.mpr hy))
    (mul_nonpos_of_nonneg_of_nonpos hl' (sub_nonpos.mpr
      ((sub_nonpos.mpr h).trans (mul_nonneg (sub_nonneg.mpr hk) hxy))))

theorem opposed (he : Upper s e) (hf : Lower s f) : Compatible e f := by
  obtain ⟨x,k,hk,hx,rfl⟩ := he
  obtain ⟨y,l,hl,hy,rfl⟩ := hf
  exact contact hk hx hl hy

theorem compatible (s : ℝ) (P : Finset ℂ) :
    ∀ e, Choice s P e → ∀ f, Choice s P f → Compatible e f := by
  rintro e ⟨_,he|he⟩ f ⟨_,hf|hf⟩
  · obtain ⟨_,_,_,_,rfl⟩ := he
    obtain ⟨_,_,_,_,rfl⟩ := hf
    exact Compatible.first rfl
  · exact opposed he hf
  · exact (opposed hf he).symm
  obtain ⟨_,_,_,_,rfl⟩ := he
  obtain ⟨_,_,_,_,rfl⟩ := hf
  exact Compatible.first rfl

theorem levels (hz : z ∈ rowModel r m n) :
    z.im = -1 ∨ z.im = 1 ∨ ∃ x, Middle (halves m n) x ∧ z=X x := by
  rcases model_cases hz with ⟨x,hx,he⟩|hh|hh
  · exact Or.inr (Or.inr ⟨x,hx,he.trans (X_smul _).symm⟩)
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact Or.inr (Or.inl rfl)
  obtain ⟨i,_,he⟩ := mem_image.mp hh
  have := congrArg Complex.im he
  simp [spoke] at this
  exact Or.inl (by linarith)

theorem middle_contact (hz : z.im = 0) (he : Choice s P e) : Compatible (0,z) e := by
  rcases he.2 with ⟨x,k,hk,_,rfl⟩|⟨y,l,hl,_,rfl⟩
  · exact Or.inl (meets_horizontal' rfl hz zero_le_one (sub_nonpos.mpr hk))
  exact Or.inl (meets_horizontal rfl hz (by simp [spoke]) (by simp [bottom];linarith))

theorem upper_contact (hz : z.im = 1) (ha : halves m n = ∅)
    (he : Choice s (rowModel r m n) e) : Compatible (spoke s,z) e := by
  rcases he with ⟨hh,⟨x,k,hk,_,rfl⟩|⟨y,l,hl,_,rfl⟩⟩
  · exact Or.inl (meets_horizontal' rfl hz le_rfl (by simp [top,spoke];linarith))
  change bottom s y l ∈ rowModel r m n at hh
  rcases levels hh with h|h|⟨a,hu,ha'⟩
  · simp [bottom] at h
    linarith
  · exact Or.inl (meets_horizontal rfl hz (by simp [spoke]) h.ge)
  simp only [Middle,ha,notMem_empty,or_false] at hu
  rw [ha',hu,X_zero]
  refine Or.inr ⟨_,left_mem_segment ..,?_⟩
  simp [turn,det,spoke]
  ring

end Rows

end System


end Directions.Critical
