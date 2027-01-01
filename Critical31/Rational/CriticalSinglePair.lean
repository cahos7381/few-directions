/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSingleInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A descending determinant step forces a unit step. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem letter (i : ℤ) :
    (∃ a : ℝ, 0 < a ∧ C.Rec i a 1) ∨
    (∃ d : ℝ, 0 < d ∧ d < 1 ∧ C.Rec i (1-d) d) ∨
    ∃ d : ℝ, 1 < d ∧ C.Rec i (d-1) d := by
  obtain ⟨r,a,hr,ha,he,hh⟩ := C.triple_symm (by have := H.count;omega) H.symm i
  rw [C.M_of_d_eq_one (H.single _),one_smul,neg_smul,add_comm (-(r • C.p i)),←sub_eq_add_neg] at he
  rcases lt_trichotomy r 1 with h|h|h
  · have hu := hh.resolve_left h.ne
    rw [abs_of_neg (sub_neg.mpr h),neg_sub] at hu
    rw [hu] at he
    exact Or.inr (Or.inl ⟨r,hr,h,he⟩)
  · rw [h] at he
    exact Or.inl ⟨a,ha,he⟩
  have hu := hh.resolve_left h.ne'
  rw [abs_of_pos (sub_pos.mpr h)] at hu
  rw [hu] at he
  exact Or.inr (Or.inr ⟨r,h,he⟩)

theorem criterion (hx : C.p i = u • C.p (i+1) - v • C.p (i+2))
    (hw : C.Rec (i+1) c d) : v*d < u*c ∧ Five u v c d :=
  C.four_criterion (by have := H.count;omega) i (H.single _) (H.single _) (H.single _)
    (H.single _) hx hw.step

theorem a_pair (h₁ : C.Rec i a 1) (h₂ : C.Rec (i+1) b 1) :
    1 < a*b ∧ Five a 1 b 1 := by
  have he := h₁.reverse zero_lt_one
  rw [div_one,inv_one] at he
  simpa only [one_mul] using H.criterion he h₂

theorem b_pair (hk : 1 < k) (h₁ : C.Rec i (1-1/k) (1/k)) (h₂ : C.Rec (i+1) c d) :
    k*d < (k-1)*c ∧ Five (k-1) k c d := by
  have hp := zero_lt_one.trans hk
  have he := h₁.reverse (one_div_pos.mpr hp)
  rw [show (1-1/k)/(1/k) = k-1 by field_simp,one_div,inv_inv] at he
  exact H.criterion he h₂

theorem b_next (hk : 1 < k) (h₁ : C.Rec i (1-1/k) (1/k)) :
    ∃ c : ℝ, 0 < c ∧ C.BA i k c := by
  rcases H.letter (i+1) with ⟨c,hc,h₂⟩|⟨d,hd,_,h₂⟩|⟨d,hd,h₂⟩
  · exact ⟨c,hc,h₁,h₂⟩
  · obtain ⟨hu,hv⟩ := H.b_pair hk h₁ h₂
    have hh := lt_mul_of_one_lt_left hd hk
    rcases hv with he|he|he|he|he <;> linarith
  have hu := (H.b_pair hk h₁ h₂).1
  linarith

end SingleContext

end IndexedSpokes

end Directions.Critical
