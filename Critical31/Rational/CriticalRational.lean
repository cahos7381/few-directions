/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatApply
public import Critical31.Rational.CriticalRatData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The six rational parameter rows, checked by the Lean kernel. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}

open RatWindow

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem ba44 (i : ℤ) (h : C.BA i 4 4) : C.CB4 i := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 ba44_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  simp only [ba44_goal,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  apply he 3 4 (1-1/4) (1/4) <;>
    apply Complex.ext <;>
    simp only [V.eval,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul] <;> norm_num

theorem ba34 (i : ℤ) (h : C.BA i 3 4) : C.CB4 i ∨ C.AA (i+2) 1 4 := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 ba34_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  simp only [ba34_goal,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · left
    apply he 3 4 (1-1/4) (1/4) <;>
      apply Complex.ext <;>
      simp only [V.eval,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul] <;> norm_num
  · right
    unfold AA
    rw [show i+2+1=i+3 by omega]
    apply he 1 1 4 1 <;>
      apply Complex.ext <;>
      simp only [V.eval,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
        smul_eq_mul] <;> norm_num

theorem ba24 (i : ℤ) (h : C.BA i 2 4) : False := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 ba24_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact (List.not_mem_nil ht).elim

theorem ba26 (i : ℤ) (h : C.BA i 2 6) : False := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 ba26_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact (List.not_mem_nil ht).elim

theorem aa31 (i : ℤ) (h : C.AA i 3 1) : C.AA (i+2) 4 1 := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 aa31_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  simp only [aa31_goal,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  unfold AA
  rw [show i+2+1=i+3 by omega]
  apply he 4 1 1 1 <;>
    apply Complex.ext <;>
    simp only [V.eval,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul] <;> norm_num

theorem aa41 (i : ℤ) (h : C.AA i 4 1) : C.AA (i+2) 4 1 := by
  obtain ⟨t,ht,he⟩ := verified H h.1 h.2 aa41_ok
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  simp only [aa41_goal,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  unfold AA
  rw [show i+2+1=i+3 by omega]
  apply he 4 1 1 1 <;>
    apply Complex.ext <;>
    simp only [V.eval,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul] <;> norm_num

theorem rational : C.RationalWindows :=
  ⟨H.ba44,H.ba34,H.ba24,H.ba26,H.aa31,H.aa41⟩

end SingleContext

end IndexedSpokes

end Directions.Critical
