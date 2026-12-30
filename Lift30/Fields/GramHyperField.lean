/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramHyperCount
/-!
# The field criterion for signed hyperbolic progressions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Hyper

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

variable {α β γ δ : ℝ} {X₀ Y₀ D : Finset ℝ}


theorem recurrence (ha : 0<α) (hb : 1<β) (i : ℕ) :
    point α β (i+2)=(β+β⁻¹) • point α β (i+1) - point α β i := by
  have ha' := ha.ne'
  have hb' := (lt_trans zero_lt_one hb).ne'
  apply Complex.ext
  · simp only [point,Complex.sub_re,Complex.smul_re,smul_eq_mul,pow_add,pow_one]
    field_simp
    ring
  simp only [point,Complex.sub_im,Complex.smul_im,smul_eq_mul,pow_add,pow_one]
  field_simp
  ring

theorem chart_exists (ha : 0<α) (hb : 1<β) :
    ∃ F : PlaneMap, F 0=0 ∧ F (point α β 0)=1 ∧ F (point α β 1)=Complex.I := by
  let r := β-β⁻¹
  have ha' := ha.ne'
  have hb' := (lt_trans zero_lt_one hb).ne'
  have hr : r≠0 := by
    have h := one_lt_mul_of_lt_of_le hb hb.le
    intro he
    have hz : β=β⁻¹ := sub_eq_zero.mp he
    rw [show β*β=1 from (congrArg (β*·) hz).trans (mul_inv_cancel₀ hb')] at h
    exact lt_irrefl _ h
  have hd : (-β⁻¹/α/r)*(-α/r)-(β*α/r)*(1/α/r)≠0 := by
    rw [show (-β⁻¹/α/r)*(-α/r)-(β*α/r)*(1/α/r)= -(r/(r*r)) by
      have h : r=β-β⁻¹ := rfl
      field_simp
      field_simp at h
      linarith]
    exact neg_ne_zero.mpr (div_ne_zero hr (mul_ne_zero hr hr))
  let F := changeAxes (-β⁻¹/α/r) (β*α/r) (1/α/r) (-α/r) 0 0 hd
  refine ⟨F,by apply Complex.ext <;> simp [F],?_,?_⟩
  · apply Complex.ext
    · simp only [F,changeAxes_re,point,pow_zero,mul_one,add_zero,Complex.one_re]
      field_simp
      have h : r=β-β⁻¹ := rfl
      field_simp at h
      linarith
    simp only [F,changeAxes_im,point,pow_zero,mul_one,add_zero,Complex.one_im]
    field_simp
    ring
  apply Complex.ext
  · simp only [F,changeAxes_re,point,pow_one,add_zero,Complex.I_re]
    field_simp
    ring
  simp only [F,changeAxes_im,point,pow_one,add_zero,Complex.I_im]
  field_simp
  have h : r=β-β⁻¹ := rfl
  field_simp at h
  linarith

theorem Run.over (o : Run P α β k) (ht : β+β⁻¹∈K) : Over K P := by
  obtain ⟨F,hF,h₀,h₁⟩ := chart_exists o.scale o.step
  have hf : ∀ x, F.linear x=F x := fun x => by rw [affine_linear F x,hF,add_zero]
  have ha : ∀ i, PointOver K (F.linear (point α β i)) := by
    intro i
    induction i using Nat.twoStepInduction with
    | zero => rw [hf,h₀];simp [PointOver]
    | one => rw [hf,h₁];simp [PointOver]
    | more i ih ih' =>
      rw [recurrence o.scale o.step,map_sub,map_smul]
      exact point_sub (point_smul ht ih') ih
  have hb : ∀ z∈P.image F, PointOver K z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [←hf]
    obtain ⟨i,_,rfl|rfl⟩ := (o.mem _).mp hx
    · exact ha i
    rw [map_neg]
    simpa using (show PointOver K ((-1:ℝ) • F.linear (point α β i))
      from point_smul (by simp) (ha i))
  have := over_image (of_coordinates hb) F.symm
  rwa [image_affine_symm] at this

theorem criterion (hn : 8≤P.card) (ha : ∀ x∈P, Hyp x) :
    Over K P ∧ (lines P).card+4=2*P.card ↔
      ∃ α β k, Run P α β k ∧ β+β⁻¹∈K := by
  constructor
  · rintro ⟨hp,hm⟩
    obtain ⟨α,β,k,o⟩ := extract ha (by rwa [←card_lines])
    exact ⟨α,β,k,o,o.trace hp (by have := o.size;omega)⟩
  rintro ⟨α,β,k,o,ht⟩
  exact ⟨o.over ht,o.count (by have := o.size;omega)⟩

end Directions.BandGap.Lift.Drop.Gram.Hyper
