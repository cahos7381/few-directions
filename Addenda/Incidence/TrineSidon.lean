module

public import Addenda.Incidence.TrineUnique

/-!
# Signed products on a free triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}
namespace TripleSet
variable (Q : TripleSet h Y)
include Q

theorem nz (hx : x ∈ Y) : x ≠ 0 := unit_ne (roots_unit Q.pos (Q.sub hx))

theorem sidon (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) (ht : t ∈ Y)
    (he : (x*y)^conductor=(z*t)^conductor) : x=z ∧ y=t ∨ x=t ∧ y=z := by
  have hs := sound_id Q.pos Q.sub
  let d := face false x + face false y - (face false z + face false t)
  have hb : ∀ i ∈ Y, -16 ≤ d i ∧ d i ≤ 16 := by
    intro i _
    have := face_bound false x i
    have := face_bound false y i
    have := face_bound false z i
    have := face_bound false t i
    dsimp [d]
    omega
  have hm : degree Y d = 0 := by
    have := face_degree hx false
    have := face_degree hy false
    have := face_degree hz false
    have := face_degree ht false
    simp only [d,degree,Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib] at *
    omega
  have hp : dot Y id d ^ conductor = 1 := by
    dsimp only [d]
    rw [dot_sub hs,dot_add hs,dot_add hs,face_dot hx,face_dot hy,face_dot hz,face_dot ht]
    simp only [Bool.false_eq_true,ite_false,id_eq,div_pow,he]
    exact div_self (pow_ne_zero _ (mul_ne_zero (Q.nz hz) (Q.nz ht)))
  have ha := Q.clean.free d hb hm hp x hx
  by_cases h : x=z
  · subst z
    rw [mul_pow,mul_pow] at he
    exact Or.inl ⟨rfl,Q.clean.inj Q.pos Q.sub ht hy (mul_left_cancel₀ (pow_ne_zero _ (Q.nz hx)) he)⟩
  by_cases h' : x=t
  · subst t
    rw [mul_comm z,mul_pow,mul_pow] at he
    exact Or.inr ⟨rfl,Q.clean.inj Q.pos Q.sub hz hy (mul_left_cancel₀ (pow_ne_zero _ (Q.nz hx)) he)⟩
  simp [d,face,h,h'] at ha
  split at ha <;> omega

theorem negated (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y) (ht : t ∈ Y) :
    x*y ≠ -(z*t) := by
  intro he
  have h : (x*y)^conductor=(z*t)^conductor := by rw [he,(show Even conductor by decide).neg_pow]
  have hg : x*y=z*t := by
    rcases Q.sidon hx hy hz ht h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  exact mul_ne_zero (Q.nz hx) (Q.nz hy) (neg_eq_self.mp ((congrArg Neg.neg hg).trans he.symm))

end TripleSet

end Trine

end Trace

end Directions
