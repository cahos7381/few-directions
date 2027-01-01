/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymParity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The constant recurrence contradicts an available even-separation direction. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

theorem constant_determinants {X Y Z W V U : ℂ}
    (hz : Z = a • Y-X) (hw : W = a • Z-Y) (hv : V = a • W-Z) (hu : U = a • V-W) :
    det X W = (a^2-1) * det X Y ∧
    det X U = ((a^2-a-1)*(a^2+a-1)) * det X Y ∧
    det W (X+(a+1) • V) = (2-a)*(a+1)*det X Y ∧
    det (X+(a+1) • V) (W+V) = (a+2)*(a^2-a-1)*det X Y := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [hu,hv,hw,hz,det_add_left,det_add_right,det_sub_left,det_sub_right,
      det_smul_left,det_smul_right,det_self,det_swap X Y] <;> ring

namespace Asym

variable (H : Asym C)
include H

theorem coefficient_lt (h : C.Flat i) : C.T-1 < 2 := by
  by_contra! hn
  have growth (n : ℕ) :
      0 ≤ det (C.p i) (C.p (i+n)) ∧
      det (C.p i) (C.p (i+n)) < det (C.p i) (C.p (i+n+1)) := by
    induction n with
    | zero => simpa using C.adj_pos i
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc,show i+(n:ℤ)+1+1=i+n+2 by omega,
        H.recurrence h n,det_sub_right,det_smul_right]
      have ht := ih.1.trans_lt ih.2
      exact ⟨ht.le,by nlinarith [mul_le_mul_of_nonneg_right hn ht.le,ih.2]⟩
  have hs := H.count
  obtain ⟨h₁,h₂⟩ := growth (C.s-1)
  have he := h₁.trans_lt h₂
  rw [show i+((C.s-1:ℕ):ℤ)+1 = i+C.s by omega,C.turn,det_neg_right,det_self,neg_zero] at he
  exact he.false

theorem impossible (h : C.Flat i) : False := by
  have hs := H.count
  let a := C.T-1
  have hp : 0 < a := sub_pos.mpr H.strict
  have hu : a < 2 := H.coefficient_lt h
  have hz : C.p (i+2) = a • C.p (i+1) - C.p i := by simpa [a] using H.recurrence h 0
  have hw : C.p (i+3) = a • C.p (i+2) - C.p (i+1) := by
    simpa only [Nat.cast_one,show i+1+2=i+3 by omega,show i+1+1=i+2 by omega] using H.recurrence h 1
  have hv : C.p (i+4) = a • C.p (i+3) - C.p (i+2) := by
    simpa only [Nat.cast_ofNat,show i+2+2=i+4 by omega,show i+2+1=i+3 by omega] using H.recurrence h 2
  have hy : C.p (i+5) = a • C.p (i+4) - C.p (i+3) := by
    simpa only [Nat.cast_ofNat,show i+3+2=i+5 by omega,show i+3+1=i+4 by omega] using H.recurrence h 3
  obtain ⟨e₁,e₂,e₃,e₄⟩ := constant_determinants hz hw hv hy
  have hd := C.adj_pos i
  have h₁ : 0 < a^2-1 := pos_of_mul_pos_left
    (e₁ ▸ C.order i (i+3) (by omega) (by omega)) hd.le
  have h₂ : 0 < a^2-a-1 := pos_of_mul_pos_left
    (pos_of_mul_pos_left (e₂ ▸ C.order i (i+5) (by omega) (by omega)) hd.le)
    (by linarith)
  rw [show a+1=C.T by unfold a;ring] at e₃ e₄
  have h₃ : 0 < det (C.p (i+3)) (C.p i+C.T • C.p (i+4)) := by
    rw [e₃]
    exact mul_pos (mul_pos (sub_pos.mpr hu) H.pos) hd
  have h₄ : 0 < det (C.p i+C.T • C.p (i+4)) (C.p (i+4)) := by
    rw [det_add_left,det_smul_left,det_self,mul_zero,add_zero]
    exact C.order _ _ (by omega) (by omega)
  have hf := C.gap_single_det (i+3) (H.single _) (H.single _) (H.four_chords i).2 h₃
    (by rw [show i+3+1=i+4 by omega];exact h₄)
  rw [show i+3+1=i+4 by omega,e₄] at hf
  exact (mul_pos (mul_pos (show 0 < a+2 by linarith) h₂) hd).ne' hf

end Asym

/-- With at least six central lines and one point per open ray, the alternating
normalization factor is one. No global assumption of central symmetry is used. -/
theorem symmetric_of_single (C : IndexedSpokes) (hs : 6 ≤ C.s) (hd : ∀ i, C.d i = 1) :
    C.T = 1 := by
  by_contra hn
  have H : Asym C := ⟨hs,lt_of_le_of_ne C.scale (Ne.symm hn),hd⟩
  obtain ⟨i,h⟩ := H.has_flat
  exact H.impossible h

end IndexedSpokes

end Directions.Critical
