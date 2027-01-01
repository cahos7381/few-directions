/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFourVector
public import Critical31.Spokes.CentrexTriple

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The three recurrences in an asymmetric fan with one point per ray. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v T : ℝ}

structure Asym (C : IndexedSpokes) : Prop where
  count : 6 ≤ C.s
  strict : 1 < C.T
  single : ∀ i : ℤ, C.d i = 1

def Rec (C : IndexedSpokes) (i : ℤ) (a r : ℝ) :=
  C.p (i+2) = a • C.p (i+1) - r • C.p i

def Minus (C : IndexedSpokes) (i : ℤ) := Rec C i (C.T-C.T⁻¹) C.T⁻¹

def Flat (C : IndexedSpokes) (i : ℤ) := Rec C i (C.T-1) 1

def Plus (C : IndexedSpokes) (i : ℤ) := Rec C i (C.T^2-1) C.T

theorem Rec.reverse (h : C.Rec i a r) (hr : 0 < r) :
    C.p i = (a/r) • C.p (i+1) - r⁻¹ • C.p (i+2) := by
  rw [h,smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,div_eq_inv_mul,sub_sub_cancel]

theorem Rec.step (h : C.Rec (i+1) a r) :
    C.p (i+3) = a • C.p (i+2) - r • C.p (i+1) := by
  rw [show i+3=i+1+2 by omega,show i+2=i+1+1 by omega]
  exact h

theorem Rec.det_step (h : C.Rec i a r) :
    det (C.p (i+1)) (C.p (i+2)) = r * det (C.p i) (C.p (i+1)) := by
  rw [h,det_sub_right,det_smul_right,det_smul_right,det_self,det_swap (C.p i)]
  ring

theorem Five.flip (h : Five u v c d) : Five c d u v := by
  unfold Five
  rcases h with he|he|he|he|he
  · right;right;right;right;linarith
  · exact Or.inr (Or.inr (Or.inr (Or.inl he.symm)))
  · exact Or.inr (Or.inr (Or.inl he.symm))
  · exact Or.inr (Or.inl he.symm)
  left;linarith

namespace Asym

variable (H : Asym C)
include H

theorem pos : 0 < C.T := zero_lt_one.trans H.strict

theorem letter (i : ℤ) : C.Minus i ∨ C.Flat i ∨ C.Plus i := by
  obtain ⟨r,a,_,_,he,hh⟩ := C.triple_asymm (by have := H.count;omega) H.strict i
  rw [C.M_of_d_eq_one (H.single _),one_smul,neg_smul,add_comm (-(r • C.p i)),←sub_eq_add_neg] at he
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr he)

theorem criterion (hx : C.p i = u • C.p (i+1) - v • C.p (i+2))
    (hw : C.Rec (i+1) c d) : v*d < u*c ∧ Five u v c d :=
  C.four_criterion (by have := H.count;omega) i (H.single _) (H.single _) (H.single _)
    (H.single _) hx hw.step

theorem flat_pair (h₁ : C.Flat i) (h₂ : C.Rec (i+1) c d) :
    1*d < (C.T-1)*c ∧ Five (C.T-1) 1 c d := by
  have he := Rec.reverse h₁ zero_lt_one
  rw [div_one,inv_one] at he
  exact H.criterion he h₂

theorem minus_pair (h₁ : C.Minus i) (h₂ : C.Rec (i+1) c d) :
    C.T*d < (C.T^2-1)*c ∧ Five (C.T^2-1) C.T c d := by
  have he := Rec.reverse h₁ (inv_pos.mpr H.pos)
  rw [inv_inv,show (C.T-C.T⁻¹)/C.T⁻¹=C.T^2-1 by
    rw [div_inv_eq_mul,sub_mul,inv_mul_cancel₀ H.pos.ne',sq]] at he
  exact H.criterion he h₂

theorem plus_pair (h₁ : C.Plus i) (h₂ : C.Rec (i+1) c d) :
    C.T⁻¹*d < (C.T-C.T⁻¹)*c ∧ Five (C.T-C.T⁻¹) C.T⁻¹ c d := by
  have he := Rec.reverse h₁ H.pos
  rw [show (C.T^2-1)/C.T=C.T-C.T⁻¹ by
    rw [div_eq_iff H.pos.ne',sub_mul,inv_mul_cancel₀ H.pos.ne',sq]] at he
  exact H.criterion he h₂

end Asym

end IndexedSpokes

end Directions.Critical
