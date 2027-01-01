/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Asymmetric.TripodDirections
public import Atlas31.Asymmetric.TripodInvariant

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Tripod

open Complex

theorem first : ∃ t : ℝ, 3/2 < t ∧ t < 2 ∧ Valid t t := by
  let f (t : ℝ) := t*t-(t+1)
  have hf : Continuous f := (continuous_id.mul continuous_id).sub
    (continuous_id.add continuous_const)
  have hm : (0:ℝ) ∈ Set.Ioo (f (3/2)) (f 2) := by norm_num [f]
  obtain ⟨t,⟨hl,hu⟩,he⟩ := intermediate_value_Ioo (by norm_num : (3:ℝ)/2 ≤ 2) hf.continuousOn hm
  exact ⟨t,hl,hu,by linarith,by linarith,sub_eq_zero.mp he,Or.inl rfl⟩

theorem second : ∃ t : ℝ, 7/5 < t ∧ t < 3/2 ∧ Valid (t*t) t := by
  let f (t : ℝ) := t*(t*t)-(t*t+1)
  have hf : Continuous f := (continuous_id.mul (continuous_id.mul continuous_id)).sub
    ((continuous_id.mul continuous_id).add continuous_const)
  have hm : (0:ℝ) ∈ Set.Ioo (f (7/5)) (f (3/2)) := by norm_num [f]
  obtain ⟨t,⟨hl,hu⟩,he⟩ :=
    intermediate_value_Ioo (by norm_num : (7:ℝ)/5 ≤ 3/2) hf.continuousOn hm
  have ht : 1 < t := by linarith
  exact ⟨t,hl,hu,one_lt_mul_of_lt_of_le ht ht.le,ht,sub_eq_zero.mp he,Or.inr (Or.inl rfl)⟩

theorem third_ratio : ∃ t : ℝ, 1 < t ∧ t < 7/5 ∧ Valid (t+t) t := by
  let f (t : ℝ) := t*(t+t)-(t+t+1)
  have hf : Continuous f := (continuous_id.mul (continuous_id.add continuous_id)).sub
    ((continuous_id.add continuous_id).add continuous_const)
  have hm : (0:ℝ) ∈ Set.Ioo (f 1) (f (7/5)) := by norm_num [f]
  obtain ⟨t,⟨hl,hu⟩,he⟩ :=
    intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 7/5) hf.continuousOn hm
  exact ⟨t,hl,hu,by linarith,hl,sub_eq_zero.mp he,Or.inr (Or.inr rfl)⟩

def Example (P : Finset ℂ) : Prop :=
  P.card = 13 ∧ (lines P).card = 12 ∧ Critical P ∧
    ¬∃ o : ℂ, ∀ z ∈ P, o+o-z ∈ P

def Inequivalent (P Q : Finset ℂ) : Prop := ∀ F : PlaneMap, P.image F ≠ Q

theorem Valid.example_of {q t : ℝ} (h : Valid q t) : Example (shape q t) :=
  ⟨h.card,h.directions,h.critical,h.no_center⟩

theorem Valid.inequivalent {q t u v : ℝ} (h : Valid q t) (h' : Valid u v) (hne : t ≠ v) :
    Inequivalent (shape q t) (shape u v) := by
  intro F he
  have he' := h.affine_ratio h' he
  subst u
  exact hne (mul_right_cancel₀ h.qnz (h.law.trans h'.law.symm))

/-- Three pairwise affinely inequivalent, noncentrally symmetric critical sets of order 13. -/
theorem three_examples : ∃ P Q R : Finset ℂ,
    Example P ∧ Example Q ∧ Example R ∧
    Inequivalent P Q ∧ Inequivalent P R ∧ Inequivalent Q R := by
  obtain ⟨a,ha,_,hA⟩ := first
  obtain ⟨b,hb,hb',hB⟩ := second
  obtain ⟨c,_,hc',hC⟩ := third_ratio
  exact ⟨_,_,_,hA.example_of,hB.example_of,hC.example_of,
    hA.inequivalent hB (by linarith),hA.inequivalent hC (by linarith),
    hB.inequivalent hC (by linarith)⟩

end Tripod

end Directions.Critical
