/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalAsymZigzag

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! At scale two a sign cannot immediately follow a flat step. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

theorem Rec.step2 (h : C.Rec (i+2) a r) :
    C.p (i+4) = a • C.p (i+3) - r • C.p (i+2) := by
  rw [show i+4=i+2+2 by omega,show i+3=i+2+1 by omega]
  exact h

def TwoTest (X Y V : ℂ) :=
  det X V = 0 ∨
    (0 < det X ((2:ℝ) • Y - V) ∧ 0 < det ((2:ℝ) • Y - V) (X+Y))

theorem scale_two_calc {X Y Z W V : ℂ} (hd : 0 < det X Y)
    (ht : T = 2)
    (hz : Z = (T-1) • Y - (1:ℝ) • X)
    (h : ((W = (T-T⁻¹) • Z - T⁻¹ • Y) ∧
      ((V = (T-1) • W - (1:ℝ) • Z) ∨ (V = (T^2-1) • W - T • Z))) ∨
      ((W = (T^2-1) • Z - T • Y) ∧
      ((V = (T-1) • W - (1:ℝ) • Z) ∨ (V = (T-T⁻¹) • W - T⁻¹ • Z)))) :
    TwoTest X Y V := by
  rcases h with ⟨hw,hv|hv⟩|⟨hw,hv|hv⟩ <;>
    simp only [TwoTest,hv,hw,hz,ht,one_smul,det_add_right,
      det_sub_left,det_sub_right,det_smul_left,det_smul_right,det_self,det_swap X Y]
  · left;ring
  · right;constructor <;> linarith
  · left;ring
  right;constructor <;> linarith

namespace Asym

variable (H : Asym C)
include H

theorem scale_two_test (ht : C.T = 2) (i : ℤ) :
    ¬ TwoTest (C.p i) (C.p (i+1)) (C.p (i+4)) := by
  have hs := H.count
  have hh := C.order i (i+4) (by omega) (by omega)
  rintro (he|⟨hl,hu⟩)
  · exact hh.ne' he
  have hw : code ((2:ℝ) • C.p (i+1) - C.p (i+4)) ∈ C.D := by
    have hx := (C.oddDir (i+1) (i+4) (by omega) (by omega) (by rw [Int.odd_iff];omega)
      _ (C.one _) _ (C.one _)).2.2
    rw [code_sub_swap]
    simpa only [ht,one_smul] using hx
  have hr : 0 < det ((2:ℝ) • C.p (i+1) - C.p (i+4)) (C.p (i+1)) := by
    rw [det_add_right,det_swap (C.p i)] at hu
    linarith
  exact hu.ne' (C.gap_single_det i (H.single _) (H.single _) hw hl hr)

theorem scale_two_boundary (ht : C.T = 2) (h₁ : C.Flat i)
    (h₂ : C.Minus (i+1) ∨ C.Plus (i+1)) : False := by
  have hg : 0 < C.T^2-C.T-1 := by norm_num [ht]
  apply H.scale_two_test ht i
  apply scale_two_calc (C.adj_pos i) ht h₁
  have hh := H.letter (i+2)
  rcases h₂ with hm|hp
  · refine Or.inl ⟨Rec.step hm,?_⟩
    rcases hh with h|h|h
    · exact (H.minus_minus hm (by rw [show i+1+1=i+2 by omega];exact h) hg).elim
    · exact Or.inl (Rec.step2 h)
    exact Or.inr (Rec.step2 h)
  refine Or.inr ⟨Rec.step hp,?_⟩
  rcases hh with h|h|h
  · exact Or.inr (Rec.step2 h)
  · exact Or.inl (Rec.step2 h)
  exact (H.plus_plus hp (by rw [show i+1+1=i+2 by omega];exact h) hg).elim

theorem flat_next (h₁ : C.Flat i) : C.Flat (i+1) := by
  rcases H.letter (i+1) with hm|h|hp
  · have he : C.T = 2 := by
      rcases H.letter (i+2) with h|h|h
      · exact (H.minus_minus hm (by rw [show i+1+1=i+2 by omega];exact h)
          (H.flat_minus h₁ hm)).elim
      · exact H.minus_flat hm (by rw [show i+1+1=i+2 by omega];exact h)
      exact H.zigzag h₁ hm h
    exact (H.scale_two_boundary he h₁ (Or.inl hm)).elim
  · exact h
  exact (H.scale_two_boundary (H.flat_plus h₁ hp) h₁ (Or.inr hp)).elim

end Asym

end IndexedSpokes

end Directions.Critical
