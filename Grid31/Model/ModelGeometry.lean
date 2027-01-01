/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridRealInput
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

namespace Model

abbrev Pt := ℤ × ℤ
def area (A B C : Pt) : ℤ := (B.1-A.1)*(C.2-A.2)-(B.2-A.2)*(C.1-A.1)
def General (S : Points) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → area a b c ≠ 0

variable {a b c u v x y z w : ℝ} {F : Form ℝ}

/-- The discriminant of a translated polynomial. -/
theorem translated (F : Form ℝ) (X Y : ℝ) :
    F.disc = (4*F.a*F.c-F.b^2)*F.val X Y
      - F.c*(2*F.a*X+F.b*Y+F.d)^2
      + F.b*(2*F.a*X+F.b*Y+F.d)*(F.b*X+2*F.c*Y+F.e)
      - F.a*(F.b*X+2*F.c*Y+F.e)^2 := by
  unfold Form.disc Form.val
  ring

theorem singular (h : a*x^2+b*x*y+c*y^2=0) (hl : u*x+v*y=0)
    (hn : x ≠ 0 ∨ y ≠ 0) : -c*u^2+b*u*v-a*v^2=0 := by
  rcases hn with hx|hy
  · apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination -v^2*h + (-c*(u*x-v*y)+b*v*x)*hl
  apply mul_left_cancel₀ (pow_ne_zero 2 hy)
  linear_combination -u^2*h + (a*(u*x-v*y)+b*u*y)*hl

theorem scale (hne : x ≠ 0 ∨ y ≠ 0) (he : x*w-y*z=0) :
    ∃ t : ℝ, z=t*x ∧ w=t*y := by
  rcases hne with hx|hy
  · refine ⟨z/x,?_,?_⟩
    · rw [div_mul_cancel₀ _ hx]
    · field_simp
      linear_combination he
  refine ⟨w/y,?_,?_⟩
  · field_simp
    linear_combination -he
  rw [div_mul_cancel₀ _ hy]

theorem no_line
    (h : a*x^2+b*x*y+c*y^2+u*x+v*y=0)
    (h' : a*z^2+b*z*w+c*w^2+u*z+v*w=0)
    (hne : x ≠ 0 ∨ y ≠ 0) (hne' : z ≠ 0 ∨ w ≠ 0) (hd : x ≠ z ∨ y ≠ w)
    (he : x*w-y*z=0) : -c*u^2+b*u*v-a*v^2=0 := by
  obtain ⟨t,rfl,rfl⟩ := scale hne he
  have ht : t ≠ 0 := by rintro rfl; simp at hne'
  have hu : t-1 ≠ 0 := by intro hh; rw [sub_eq_zero.mp hh] at hd; simp at hd
  have hq : a*x^2+b*x*y+c*y^2=0 := by
    apply mul_left_cancel₀ (mul_ne_zero ht hu)
    linear_combination h' - t*h
  exact singular hq (by linear_combination h - hq) hne

theorem diff_ne {A B : Pt} (h : A ≠ B) :
    (B.1:ℝ)-A.1 ≠ 0 ∨ (B.2:ℝ)-A.2 ≠ 0 := by
  by_contra! he
  exact h (Prod.ext (by exact_mod_cast (sub_eq_zero.mp he.1).symm)
    (by exact_mod_cast (sub_eq_zero.mp he.2).symm))

theorem shifted {X Y x' y' : ℝ} (h : F.val X Y = 0) (h' : F.val x' y' = 0) :
    F.a*(x'-X)^2+F.b*(x'-X)*(y'-Y)+F.c*(y'-Y)^2+
      (2*F.a*X+F.b*Y+F.d)*(x'-X)+(F.b*X+2*F.c*Y+F.e)*(y'-Y)=0 := by
  unfold Form.val at *
  linear_combination h' - h

theorem general {S : Points} (hd : F.disc ≠ 0) (h : OnReal F S) : General S := by
  intro A ha B hb C hc hab hac hbc he
  have hm : (B.1:ℝ)-A.1 ≠ (C.1:ℝ)-A.1 ∨ (B.2:ℝ)-A.2 ≠ (C.2:ℝ)-A.2 := by
    rw [Ne,Ne,sub_left_inj,sub_left_inj]
    by_contra! hh
    exact hbc (Prod.ext (by exact_mod_cast hh.1) (by exact_mod_cast hh.2))
  have ht := no_line (shifted (h A ha) (h B hb)) (shifted (h A ha) (h C hc))
    (diff_ne hab) (diff_ne hac) hm (by unfold area at he; exact_mod_cast he)
  apply hd
  rw [translated F A.1 A.2,h A ha]
  linear_combination ht

end Model

end Directions.Grid
