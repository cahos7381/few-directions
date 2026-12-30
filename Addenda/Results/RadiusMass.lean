module

public import Addenda.Results.RadiusMoment

/-!
# Two large weights must have the same frequency up to conjugation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

local notation "W" => Conductor.weight

theorem at_most_one (ha : conj a ≠ a) (hb : conj b ≠ b) (hab : a ≠ b)
    (hd : conj a ≠ b) (hp : ‖p‖ = 1) : ‖W a r p‖ + ‖W b r p‖ ≤ 1 := by
  have hu : conj b ≠ a := fun e => hd (by rw [←e,starRingEnd_self_apply])
  by_cases e : r = a
  · subst r
    simp [Conductor.weight,ha,hab,hd,hp]
  by_cases f : r = b
  · subst r
    simp [Conductor.weight,hb,hab.symm,hu,hp]
  by_cases g : conj r = a
  · simp [Conductor.weight,e,f,g,hab,hp]
  by_cases h' : conj r = b
  · simp [Conductor.weight,e,f,hab.symm,h',hp]
  simp [Conductor.weight,e,f,g,h']

theorem zero_one (ha : conj a ≠ a) (hp : ‖p‖ = 1) : ‖W a r p‖ = 0 ∨ ‖W a r p‖ = 1 := by
  by_cases e : r = a
  · subst r
    right
    simp [Conductor.weight,ha,hp]
  by_cases f : conj r = a
  · right
    rw [Conductor.weight,ite_eq_right e,ite_eq_left f,zero_sub,norm_neg,norm_conj,hp]
  left
  rw [Conductor.weight,ite_eq_right e,ite_eq_right f,sub_zero,norm_zero]

theorem short_sum (he : p+x+y+z = 0) (hp : p ≠ 0) (hu : ‖p‖ ≠ 1)
    (hx : ‖x‖ = 0 ∨ ‖x‖ = 1) (hy : ‖y‖ = 0 ∨ ‖y‖ = 1)
    (hz : ‖z‖ = 0 ∨ ‖z‖ = 1) : 2 ≤ ‖x‖+‖y‖+‖z‖ := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
    first | (rw [hx,hy,hz];norm_num;done) |
      (simp only [norm_eq_zero] at hx hy hz
       simp only [hx,hy,hz,add_zero,add_eq_zero_iff_eq_neg] at he
       first | exact (hp he).elim | exact (hu (by rwa [he,norm_neg])).elim)

theorem Collected.tied (H : Collected j x z w a b c)
    (hj : (j:ℂ) ≠ 0) (hu : ‖(j:ℂ)‖ ≠ 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hb : conj b ≠ b) : conj a = a ∨ a = b ∨ a = conj b := by
  by_contra! hh
  obtain ⟨ha,hab,hba⟩ := hh
  have hd : conj a ≠ b := fun e => hba (by rw [←e,starRingEnd_self_apply])
  have h₁ := H a
  have h₂ := H b
  have ea : W a a (j*x) = j*x := by simp [Conductor.weight,ha]
  have eb : W a b (j*z) = 0 := by simp [Conductor.weight,hab.symm,hba.symm]
  have ec : W b a (j*x) = 0 := by simp [Conductor.weight,hab,hd]
  have ed : W b b (j*z) = j*z := by simp [Conductor.weight,hb]
  rw [ea,eb,add_zero] at h₁
  rw [ec,ed,zero_add] at h₂
  have h₃ := short_sum h₁ (mul_ne_zero hj (unit_ne hx)) (by rwa [norm_mul,hx,mul_one])
    (zero_one ha hw) (zero_one ha (by rw [norm_mul,hw,hx,one_mul]))
    (zero_one ha (by rw [norm_mul,hw,hz,one_mul]))
  have h₄ := short_sum h₂ (mul_ne_zero hj (unit_ne hz)) (by rwa [norm_mul,hz,mul_one])
    (zero_one hb hw) (zero_one hb (by rw [norm_mul,hw,hx,one_mul]))
    (zero_one hb (by rw [norm_mul,hw,hz,one_mul]))
  have h₅ := at_most_one (r := c) ha hb hab hd hw
  have h₆ := at_most_one (r := c*a) ha hb hab hd (show ‖w*x‖ = 1 by rw [norm_mul,hw,hx,one_mul])
  have h₇ := at_most_one (r := c*b) ha hb hab hd (show ‖w*z‖ = 1 by rw [norm_mul,hw,hz,one_mul])
  linarith only [h₃,h₄,h₅,h₆,h₇]

end Radius

end Directions
