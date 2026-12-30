/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfFixed

/-!
# Matched cubic sectors give a forbidden reflection
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {x y z a b c r s t : ℂ}

structure Pair (d : ℕ) (F : Form) (x a r : ℂ) : Prop where
  cubic : x∈roots 3
  first : a∈roots d
  second : r∈roots d
  plus : Reads d F (x*a)
  minus : Reads d F (-(x*r))

theorem Strands.sector (h : Strands d F) (hx : x∈roots 3) : ∃ a r, Pair d F x a r := by
  have he := (mem_roots (by decide)).mp hx
  obtain ⟨a,ha,hp⟩ := h.sees x (by rw [mem_roots (by decide),show (6:ℕ)=3*2 by decide,
    pow_mul,he,one_pow])
  obtain ⟨r,hr,hn⟩ := h.sees (-x) (by rw [mem_roots (by decide),show (6:ℕ)=3*2 by decide,
    pow_mul,show (-x)^3= -(x^3) by ring,he];norm_num)
  rw [neg_mul] at hn
  exact ⟨a,r,hx,ha,hr,hp,hn⟩

structure Cycle (x y z : ℂ) : Prop where
  product : x*y*z=1
  full : ∀ w∈roots 3,w=x ∨ w=y ∨ w=z

theorem Cycle.turn (h : Cycle x y z) : Cycle y z x :=
  ⟨by rw [←h.product];ring,fun w hw => by have := h.full w hw;tauto⟩

theorem triple_cycle {w : ℂ} (hw : IsPrimitiveRoot w 3) : Cycle 1 w (w^2) := by
  refine ⟨by rw [one_mul,←pow_succ',hw.pow_eq_one],fun x hx => ?_⟩
  obtain ⟨i,hi,rfl⟩ := hw.eq_pow_of_pow_eq_one ((mem_roots (by decide)).mp hx)
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp

theorem Strands.blocked (h : Strands d F) (h₀ : Cycle x y z)
    (p : Pair d F x a r) (q : Pair d F y b s) (u : Pair d F z c t)
    (ha : a=r) (hb : b=t) (hc : c=s) (he : a^2=b*c) : False := by
  subst r t s
  have hn (x a : ℂ) (hx : x∈roots 3) (ha : a∈roots d) : x*a≠0 :=
    mul_ne_zero (unit_ne (roots_unit (by decide) hx)) (unit_ne (roots_unit h.pos ha))
  have hm : x^2=y*z := by
    apply mul_left_cancel₀ (unit_ne (roots_unit (by decide) p.cubic))
    linear_combination ((mem_roots (by decide)).mp p.cubic) - h₀.product
  have hw : (x*a)^2=y*z*(b*c) := by rw [mul_pow,he,hm]
  apply h.no_reflection (hn _ _ p.cubic p.first) p.plus p.minus
  intro w h₁
  have claim (i j : ℂ) (hj : Reads d F j) (hi : i≠0) (he : i*j=(x*a)^2) :
      Reads d F ((x*a)^2/i) := by rwa [←he,mul_div_cancel_left₀ _ hi]
  rcases Polar.half_sign (by decide : 0<3) h₁ with h₂|h₂
  · rcases h₀.full _ ((mem_roots (by decide)).mpr h₂) with rfl|rfl|rfl
    · exact ⟨a,p.first,p.plus,claim _ _ p.plus (hn _ _ p.cubic p.first) (sq _).symm⟩
    · exact ⟨b,q.first,q.plus,claim _ _ u.plus (hn _ _ q.cubic q.first) (by rw [hw];ring)⟩
    exact ⟨c,u.first,u.plus,claim _ _ q.plus (hn _ _ u.cubic u.first) (by rw [hw];ring)⟩
  have h₃ : -w∈roots 3 := by
    rw [mem_roots (by decide),show (-w)^3= -(w^3) by ring,h₂,neg_neg]
  rcases h₀.full _ h₃ with e|e|e
  · rw [neg_eq_iff_eq_neg.mp e]
    refine ⟨a,p.first,?_,?_⟩
    · rw [neg_mul];exact p.minus
    rw [neg_mul]
    exact claim _ _ p.minus (neg_ne_zero.mpr (hn _ _ p.cubic p.first)) (by ring)
  · rw [neg_eq_iff_eq_neg.mp e]
    refine ⟨c,q.second,?_,?_⟩
    · rw [neg_mul];exact q.minus
    rw [neg_mul]
    exact claim _ _ u.minus (neg_ne_zero.mpr (hn _ _ q.cubic q.second)) (by rw [hw];ring)
  rw [neg_eq_iff_eq_neg.mp e]
  refine ⟨b,u.second,?_,?_⟩
  · rw [neg_mul];exact u.minus
  rw [neg_mul]
  exact claim _ _ q.minus (neg_ne_zero.mpr (hn _ _ u.cubic u.second)) (by rw [hw];ring)

end Residue
end HalfFan

end Directions.BandGap.Lift

