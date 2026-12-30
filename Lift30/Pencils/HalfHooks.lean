/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfHarmonic

/-!
# Matching the two complete sectors with the remaining positive endpoint
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form} {R : ℂ → ℂ → Prop}
    {w a b c s t x y z l r : ℂ}

theorem Five.reflect (h : Five d F R) :
    ∃ G : Form,G.Proper ∧ ∀ w∈roots 3,∀ u∈roots d,
      (Reads d F (w*u) → G.Holds (w*u) (w^2*u)) ∧
      (Reads d F (-(w*u)) → G.Holds (-(w*u)) (-(w^2*u))) := by
  obtain ⟨σ,h₁,h₂⟩ := split_galois h.pos h.coprime
  let G := compose (gal σ F) (swap F)
  have he {z : ℂ} (hz : Reads d F z) : G.Holds z (σ z) := by
    obtain ⟨x,hx,ha⟩ := hz
    have hr := gal_holds σ ha
    rw [h₁ x hx] at hr
    exact compose_holds (swap_iff.mpr ha) hr
  refine ⟨G,compose_proper (swap_proper h.proper) (gal_proper σ h.proper),
    fun w hw u hu => ⟨fun ha => ?_,fun ha => ?_⟩⟩
  · simpa only [map_mul,h₂ _ hw,h₁ _ hu] using he ha
  simpa only [map_mul,map_neg,h₂ _ hw,h₁ _ hu] using he ha


structure Hooks (d : ℕ) (F : Form) (w a b c s t : ℂ) : Prop where
  primitive : IsPrimitiveRoot w 3
  ha : a∈roots d
  one : Reads d F a
  left : Pair d F w b s
  right : Pair d F (w^2) c t

theorem Five.match_hooks (h : Five d F R) (k : Hooks d F w a b c s t) :
    ∃ r∈roots d, a*r=b*s ∧ a*r=c*t ∧ a+b+c=r+s+t := by
  have hw := k.primitive
  have q := k.left
  have u := k.right
  obtain ⟨G,hg,hr⟩ := h.reflect
  have ho := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime)
  have pair {x a r : ℂ} (h : Pair d F x a r) :
      G.a*(a-r)=G.c*x-G.b*x^2 ∧ G.a*(a*r)=G.d :=
    paired_line h.cubic (no_opposite ho h.first h.second)
      ((hr _ h.cubic _ h.first).1 h.plus) ((hr _ h.cubic _ h.second).2 h.minus)
  obtain ⟨h₂,g₂⟩ := pair q
  obtain ⟨h₃,g₃⟩ := pair u
  have ha : G.a≠0 := by
    intro h₄
    have hb := hg.top.resolve_left (not_not.mpr h₄)
    have hn := unit_ne (roots_unit (by decide) q.cubic)
    apply hw.ne_one (by decide)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero 3 hn))
    linear_combination h₃ - w*h₂ - ((c-t)-w*(b-s))*h₄
  let r := b*s/a
  have na := unit_ne (roots_unit h.pos k.ha)
  have e : a*r=b*s := mul_div_cancel₀ _ na
  have e' : a*r=c*t := e.trans (mul_left_cancel₀ ha (g₂.trans g₃.symm))
  have hr₀ : r∈roots d := by
    unfold r
    rw [mem_roots h.pos,div_pow,mul_pow,(mem_roots h.pos).mp k.ha,(mem_roots h.pos).mp q.first,
      (mem_roots h.pos).mp q.second,mul_one,div_one]
  have h₀ := square_line (one_mem_roots (by decide : 0<3))
    ((hr _ (one_mem_roots (by decide)) _ k.ha).1 (by rw [one_mul];exact k.one))
  have h₁ : G.a*(a-r)=G.c-G.b := by
    apply mul_left_cancel₀ na
    have g₁ : G.a*(a*r)=G.d := by rw [e,g₂]
    linear_combination h₀ - g₁
  refine ⟨r,hr₀,e,e',?_⟩
  apply mul_left_cancel₀ ha
  linear_combination h₁ + h₂ + h₃ + (G.c - G.b*(w^2-w+1))*(primitive_cube hw)

theorem sixth_of_third {u : ℂ} (hu : u∈roots 3) : u∈roots 6 := by
  rw [mem_roots (by decide),show (6:ℕ)=3*2 by decide,pow_mul,(mem_roots (by decide)).mp hu,one_pow]

theorem Five.matched (h : Five d F R) (k : Hooks d F w a b c s t) :
    b=t ∧ c=s ∧ a^2=b*c := by
  obtain ⟨r,hr,hp,hq,hu⟩ := h.match_hooks k
  have q := k.left
  have u := k.right
  have ho := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime)
  have hn := k.primitive.ne_one (by decide)
  have wn := unit_ne (roots_unit (by decide) q.cubic)
  have h₁ : a≠w*b := by
    rw [←one_mul a]
    exact distinct_labels h.pos h.coprime (one_mem_roots (by decide))
      (sixth_of_third q.cubic) k.ha q.first hn.symm
  have h₂ : a≠w^2*c := by
    rw [←one_mul a]
    apply distinct_labels h.pos h.coprime (one_mem_roots (by decide))
      (sixth_of_third u.cubic) k.ha u.first
    intro he
    apply hn
    apply mul_left_cancel₀ (pow_ne_zero 2 wn)
    rw [←pow_succ,k.primitive.pow_eq_one,mul_one,he.symm]
  rcases matching h.coprime h.pos k.ha q.first u.first hr q.second u.second hp hq hu with
    ⟨e,f,g,l⟩|⟨e,f,g,l⟩|⟨e,f,g,l⟩
  · exact ⟨f,g,l⟩
  · have he : a*(w^2*c)=(w*b)^2 := by rw [mul_pow,l];ring
    have hx := mul_ne_zero wn (unit_ne (roots_unit h.pos q.first))
    exact (harmonic_impossible ho h.proper hx h₂ he q.plus (by rw [e];exact q.minus)
      k.one u.plus).elim
  have he : a*(w*b)=(w^2*c)^2 := by
    rw [mul_pow,l,←pow_mul,show 2*2=3+1 by decide,pow_succ,k.primitive.pow_eq_one];ring
  have hx := mul_ne_zero (pow_ne_zero 2 wn) (unit_ne (roots_unit h.pos u.first))
  exact (harmonic_impossible ho h.proper hx h₁ he u.plus (by rw [e];exact u.minus)
    k.one q.plus).elim

end Residue
end HalfFan

end Directions.BandGap.Lift

