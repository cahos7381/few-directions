/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymPairs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The five vectors following a flat, negative and positive step. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

set_option maxHeartbeats 600000 in
theorem zigzag_equations {X Y Z W V : ℂ} (ht : 0 < T)
    (hz : Z = (T-1) • Y - (1:ℝ) • X)
    (hw : W = (T-T⁻¹) • Z - T⁻¹ • Y)
    (hv : V = (T^2-1) • W - T • Z) :
    det (T • X+V) (Y+Z) = -(T*(T-2)*(T+1))*det X Y ∧
    T * det (T • X+V) Z = (T-1)*(T^2-T-1)*det X Y ∧
    det (X+T • V) W = (T^2-2*T-1)*det X Y ∧
    det (X+T • V) (W+V) = T^2*(T-2)*(T+1)*det X Y := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [hv,hw,hz,one_smul,det_add_left,det_add_right,det_sub_left,det_sub_right,
      det_smul_left,det_smul_right,det_self,det_swap X Y] <;>
    field_simp <;> ring

namespace Asym

variable (H : Asym C)
include H

theorem four_chords (i : ℤ) :
    code (C.T • C.p i + C.p (i+4)) ∈ C.D ∧ code (C.p i + C.T • C.p (i+4)) ∈ C.D := by
  have hs := H.count
  have hh := (C.evenDir i (i+4) (by omega) (by omega) (by rw [Int.even_iff];omega)
    _ (C.one _) _ (C.one _)).2
  simpa only [one_smul] using hh.symm

theorem zigzag (h₁ : C.Flat i) (h₂ : C.Minus (i+1)) (h₃ : C.Plus (i+2)) : C.T = 2 := by
  have ht := H.strict
  have hs := H.count
  have h₄ : C.p (i+4) = (C.T^2-1) • C.p (i+3) - C.T • C.p (i+2) := by
    rw [show i+4=i+2+2 by omega,show i+3=i+2+1 by omega]
    exact h₃
  obtain ⟨e₁,e₂,e₃,e₄⟩ := zigzag_equations H.pos h₁ (Rec.step h₂) h₄
  have hd := C.adj_pos i
  have hg := H.flat_minus h₁ h₂
  obtain ⟨hc,hd'⟩ := H.four_chords i
  rcases lt_trichotomy C.T 2 with hl|he|hu
  · have hn : C.T^2-2*C.T-1 < 0 := by nlinarith
    have hv : 0 < det (C.p (i+3)) (C.p i + C.T • C.p (i+4)) := by
      rw [det_swap,e₃]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hn hd)
    have hw : 0 < det (C.p i + C.T • C.p (i+4)) (C.p (i+4)) := by
      rw [det_add_left,det_smul_left,det_self,mul_zero,add_zero]
      exact C.order _ _ (by omega) (by omega)
    have hf := C.gap_single_det (i+3) (H.single _) (H.single _) hd' hv
      (by rw [show i+3+1=i+4 by omega];exact hw)
    rw [show i+3+1=i+4 by omega,e₄] at hf
    have ha := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero H.pos.ne') (sub_neg.mpr hl)
    have hb := mul_neg_of_neg_of_pos ha (add_pos H.pos zero_lt_one)
    exact ((mul_neg_of_neg_of_pos hb hd).ne hf).elim
  · exact he
  have hv : 0 < det (C.T • C.p i+C.p (i+4)) (C.p (i+2)) := by
    apply pos_of_mul_pos_right _ H.pos.le
    rw [e₂]
    exact mul_pos (mul_pos (sub_pos.mpr ht) hg) hd
  have hn := mul_pos (mul_pos (mul_pos H.pos (sub_pos.mpr hu)) (add_pos H.pos zero_lt_one)) hd
  have hw : det (C.T • C.p i+C.p (i+4)) (C.p (i+1)+C.p (i+2)) < 0 := by
    rw [e₁,neg_mul]
    exact neg_lt_zero.mpr hn
  have hx : 0 < det (C.p (i+1)) (C.T • C.p i+C.p (i+4)) := by
    rw [det_add_right] at hw
    rw [det_swap]
    linarith
  have hf := C.gap_single_det (i+1) (H.single _) (H.single _) hc hx
    (by rw [show i+1+1=i+2 by omega];exact hv)
  rw [show i+1+1=i+2 by omega] at hf
  exact (hw.ne hf).elim

end Asym

end IndexedSpokes

end Directions.Critical
