/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.TraceSharp
public import Fourteen.Maps

/-!
# Four marked points determine the order of a member of the trace family
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

namespace TracePole
variable {q k : ℕ} {x y u : ℂ} {F : Form} {X : Finset ℂ}

theorem fixed_pair (hf : F.Proper) (ha : F.Holds 1 1) (hb : F.Holds (-1) (-1))
    (hc : F.Holds x y) (hd : F.Holds (u*x) (u*y)) (hu : u≠1) :
    x=y ∨ u*x*y= -1 := by
  rw [Form.Holds] at ha hb hc hd
  have h₁ : F.d = F.a := by linear_combination -(ha+hb)/2
  have h₂ : F.c = F.b := by linear_combination (hb-ha)/2
  rw [h₁,h₂] at hc hd
  by_cases h : F.a=0
  · have hn : F.b≠0 := hf.top.resolve_left (not_not.mpr h)
    rw [h] at hc
    left
    apply mul_left_cancel₀ hn
    linear_combination -hc
  right
  apply mul_left_cancel₀ (mul_ne_zero h (sub_ne_zero.mpr hu))
  linear_combination hd-u*hc

theorem order_eq (hx : IsPrimitiveRoot x (6*q)) (hy : IsPrimitiveRoot y (6*k))
    (hu : u^6=1) (he : x=y ∨ u*x*y= -1) : q=k := by
  have hs (a b : ℂ) (n : ℕ) (h : u*a*b= -1) (hb : b^(6*n)=1) : a^(6*n)=1 := by
    have ht := congrArg (·^(6*n)) h
    simp only [mul_pow,hb,pow_mul u,hu,one_pow,mul_one,one_mul] at ht
    exact ht.trans (by rw [pow_mul];norm_num)
  have h₁ : x^(6*k)=1 := by
    rcases he with rfl|h
    · exact hy.pow_eq_one
    exact hs x y k h hy.pow_eq_one
  have h₂ : y^(6*q)=1 := by
    rcases he with rfl|h
    · exact hx.pow_eq_one
    exact hs y x q (by rw [mul_right_comm,h]) hx.pow_eq_one
  have := Nat.dvd_antisymm (hx.dvd_of_pow_eq_one _ h₁) (hy.dvd_of_pow_eq_one _ h₂)
  omega

abbrev Ticket (X : Finset ℂ) := X × X × X × X × ↥(roots 6)

/-- The images of four specified points, and a sixth root of unity. -/
structure Marked (q : ℕ) {X : Finset ℂ} (t : Ticket X) (x : ℂ) (F : Form) : Prop where
  order : IsPrimitiveRoot x (6*q)
  ne : t.2.2.2.2.val ≠ 1
  proper : F.Proper
  plus : F.Holds 1 t.1.val
  minus : F.Holds (-1) t.2.1.val
  first : F.Holds x t.2.2.1.val
  next : F.Holds (t.2.2.2.2.val*x) t.2.2.2.1.val

theorem Marked.unique {t : Ticket X} {G : Form} (a : Marked q t x F) (b : Marked k t y G) :
    q=k := by
  apply order_eq a.order b.order ((mem_roots (by decide : 0<6)).mp t.2.2.2.2.property)
  exact fixed_pair (compose_proper a.proper (swap_proper b.proper))
    (compose_holds a.plus (swap_iff.mpr b.plus)) (compose_holds a.minus (swap_iff.mpr b.minus))
    (compose_holds a.first (swap_iff.mpr b.first)) (compose_holds a.next (swap_iff.mpr b.next)) a.ne

end TracePole

end Fourteen
