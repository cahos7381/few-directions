module

public import Directions.Occupancy.ViewRow
public import Directions.Occupancy.STIncidence

/-!
# A triangle shape and the planar point determined by a triple of viewing slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

/-- The shape coordinates of three consecutive anchors.
After translating and scaling the first two points are (0,0) and (1,t). -/
structure Shape where
  t : ℝ
  u : ℝ
  v : ℝ

def triangle (a b c : ℂ) : Shape :=
  ⟨slope a b,(c.re-a.re)/(b.re-a.re),(c.im-a.im)/(b.re-a.re)⟩

def eye (x y z : ℝ) : ℂ := ⟨z,(x-z)/(x-y)⟩

def Agrees (A : Shape) (x y z : ℝ) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    A.v = (eye x y z).im * A.t + (eye x y z).re * A.u - (eye x y z).im*y

variable {a b c p : ℂ} {x y z x' y' z' : ℝ} {A B : Shape}

theorem diff_slope (ha : p.re ≠ a.re) :
    a.im-p.im = slope p a * (a.re-p.re) :=
  (ratio ha ▸ div_mul_cancel₀ (a.im-p.im) (sub_ne_zero.mpr ha.symm)).symm

theorem agrees (hu : a.re ≠ b.re) (ha : p.re ≠ a.re)
    (hb : p.re ≠ b.re) (hc : p.re ≠ c.re)
    (h₁ : x = slope p a) (h₂ : y = slope p b) (h₃ : z = slope p c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Agrees (triangle a b c) x y z := by
  refine ⟨hxy,hxz,hyz,?_⟩
  have ea := diff_slope ha
  have eb := diff_slope hb
  have ec := diff_slope hc
  rw [←h₁] at ea
  rw [←h₂] at eb
  rw [←h₃] at ec
  simp only [triangle,eye,ratio hu]
  have hd := sub_ne_zero.mpr hu.symm
  have hs := sub_ne_zero.mpr hxy
  field_simp
  linear_combination (x-y)*ec - (x-z)*eb + (y-z)*ea

theorem Agrees.inject (ha : Agrees A x y z) (hb : Agrees A x' y' z')
    (he : eye x y z = eye x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hxy,hxz,hyz,hu⟩ := ha
  obtain ⟨hxy',_,_,hv⟩ := hb
  rw [←he] at hv
  have hh : (eye x y z).im ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxz) (sub_ne_zero.mpr hxy)
  have hz : z = z' := congrArg Complex.re he
  have hy : y = y' := mul_left_cancel₀ hh (by linarith)
  subst y' z'
  have hs : (x-z)/(x-y) = (x'-z)/(x'-y) := congrArg Complex.im he
  rw [div_eq_div_iff (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxy')] at hs
  exact ⟨mul_left_cancel₀ (sub_ne_zero.mpr hyz) (by nlinarith),rfl,rfl⟩

def line (A B : Shape) : ℂ := ⟨(A.u-B.u)/(B.t-A.t),(A.v-B.v)/(B.t-A.t)⟩

theorem Agrees.line (ha : Agrees A x y z) (hb : Agrees B x y z) (ht : A.t ≠ B.t) :
    ST.Hit (Views.line A B) (eye x y z) := by
  have h₁ := ha.2.2.2
  have h₂ := hb.2.2.2
  simp only [ST.Hit,ST.val,Views.line]
  have hd := sub_ne_zero.mpr ht.symm
  field_simp
  linear_combination h₂ - h₁

end Views

end Directions
