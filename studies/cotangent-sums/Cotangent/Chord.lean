/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof on rational cotangents.
-/
module

public import Cotangent.Base

/-!
# The chord involution and its exceptional endpoints
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Cotangent

variable {x y z p c : ℂ} {h : ℕ}
namespace Chord

def Through (p x y : ℂ) : Prop := p + x*y*conj p = x+y

def partner (p x : ℂ) := (p-x)/(1-x*conj p)

theorem through_partner (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    Through p x (partner p x) := by
  have hn : 1-x*conj p ≠ 0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, hx, norm_conj, one_mul] at hh
    exact hp hh.symm
  have he : (1-x*conj p)*partner p x = p-x := mul_div_cancel₀ _ hn
  unfold Through
  linear_combination -he

theorem through_unique (hp : ‖p‖ ≠ 1) (hx : ‖x‖ = 1)
    (hy : Through p x y) (hz : Through p x z) : y = z := by
  have hn : x*conj p-1 ≠ 0 := by
    intro he
    have e := congrArg norm (sub_eq_zero.mp he)
    rw [norm_mul,hx,norm_conj,one_mul,norm_one] at e
    exact hp e
  apply mul_left_cancel₀ hn
  unfold Through at hy hz
  linear_combination hy-hz

theorem Through.partner_eq (hc : Through p x y) (hx : ‖x‖ = 1) (hp : ‖p‖ ≠ 1) :
    partner p x = y := through_unique hp hx (through_partner hx hp) hc

theorem Through.swap (h : Through p x y) : Through p y x := by
  rw [Through,mul_comm y,add_comm y]
  exact h

theorem tangent_bound {T : Finset ℂ} (hn : ‖p‖ ≠ 1) (hu : ∀ t ∈ T, ‖t‖ = 1) :
    (T.filter fun t => partner p t = t).card ≤ 2 := by
  have he (x : ℂ) (hx : x ∈ T.filter fun t => partner p t = t) :
      conj p * x ^ 2 + (-2) * x + p = 0 := by
    obtain ⟨hxT, he⟩ := mem_filter.mp hx
    have ha := through_partner (hu _ hxT) hn
    rw [Through, he] at ha
    linear_combination ha
  by_contra! hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hc
  have := (Grid.quadratic_vanish hxy hxz hyz (he _ hx) (he _ hy) (he _ hz)).2.1
  norm_num at this

end Chord

open Chord

namespace Solo

theorem rotate_through (hu : ‖c‖ = 1) (hc : Through p x y) :
    Through (c*p) (c*x) (c*y) := by
  rw [Through,map_mul]
  unfold Through at hc
  linear_combination c*hc + (c*x*y*conj p)*unit_conj hu

end Solo

namespace Polar

/-- Endpoints of non-diametral chords or tangents. Both ends of a
nondegenerate chord are counted. -/
def hits (h : ℕ) (p : ℂ) := (roots h).filter fun x =>
  partner p x ∈ roots h ∧ partner p x ≠ -x

theorem mem_hits : x ∈ hits h p ↔ x ∈ roots h ∧ partner p x ∈ roots h ∧ partner p x ≠ -x :=
  mem_filter

theorem hit_chord (hh : 0 < h) (hp : ‖p‖ ≠ 1) (hx : x ∈ hits h p) :
    Through p x (partner p x) :=
  through_partner (roots_unit hh (mem_hits.mp hx).1) hp

end Polar

end Cotangent
