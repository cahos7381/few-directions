/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSinglePeriod

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Rational prefix obstructions and elimination of descending determinant steps. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}


theorem RationalWindows.no_aa41 (R : C.RationalWindows) (h : C.AA i 4 1) : False := by
  refine C.no_unipotent (fun j => C.AA j 4 1) 2 4 (by norm_num) ?_ h
  intro j hj
  refine ⟨R.aa41 _ hj,?_⟩
  intro z
  have he := hj.1
  rw [show j+2+1=j+3 by omega,hj.2.step,he]
  simp only [det_sub_right,det_smul_right]
  constructor <;> ring

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem no_ba44 (S : C.SymbolicWindows) (R : C.RationalWindows)
    (h : C.BA i 4 4) : False := by
  refine C.no_unipotent (fun j => C.BA j 4 4) 3 2 (by norm_num) ?_ h
  intro j hj
  obtain ⟨hr,hw⟩ := R.ba44 _ hj
  refine ⟨(H.b_ba S R (by norm_num) hw).2,?_⟩
  intro z
  have he := hj.1
  rw [show j+3+1=j+4 by omega,hr.step2,hj.2.step,he]
  simp only [det_sub_right,det_smul_right]
  constructor <;> ring

theorem no_b (S : C.SymbolicWindows) (R : C.RationalWindows)
    (hd : 0 < d) (hu : d < 1) (h : C.Rec i (1-d) d) : False := by
  have hk : 1 < d⁻¹ := (one_lt_inv₀ hd).mpr hu
  obtain ⟨he,hh⟩ := H.b_ba (i:=i) S R hk (by rw [one_div,inv_inv];exact h)
  rcases he with he|he
  · rw [he] at hh
    exact H.no_ba44 S R hh
  rw [he] at hh
  rcases R.ba34 _ hh with h'|h'
  · exact H.no_ba44 S R (H.b_ba S R (by norm_num) h'.2).2
  exact R.no_aa41 (i:=i+1) ⟨hh.2,by rw [show i+1+1=i+2 by omega];exact h'.1⟩

theorem all_a (S : C.SymbolicWindows) (R : C.RationalWindows) : C.AllA := by
  have h₁ (i : ℤ) : (∃ a : ℝ, 0 < a ∧ C.Rec i a 1) ∨ C.delta i < C.delta (i+1) := by
    rcases H.letter i with ha|⟨d,hd,hu,hb⟩|⟨d,hd,hc⟩
    · exact Or.inl ha
    · exact (H.no_b S R hd hu hb).elim
    right
    rw [hc.delta_eq]
    exact lt_mul_of_one_lt_left (C.delta_pos _) hd
  have h₂ (i : ℤ) : C.delta i ≤ C.delta (i+1) := by
    rcases h₁ i with ⟨_,_,h⟩|h
    · rw [h.delta_eq,one_mul]
    exact h.le
  have h₃ (i : ℤ) (n : ℕ) : C.delta i ≤ C.delta (i+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      exact ih.trans (h₂ _)
  intro i
  apply (h₁ i).resolve_right
  have hs := C.two
  have hh := h₃ (i+1) (C.s-1)
  rw [show i+1+((C.s-1:ℕ):ℤ)=i+C.s by omega,C.delta_period i] at hh
  exact hh.not_gt

end SingleContext

end IndexedSpokes

end Directions.Critical
