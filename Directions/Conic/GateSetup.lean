module

public import Directions.Conic.GateExtract

/-!
# Putting the chosen first label at the pole of a slope chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


structure Cut (A : Finset ℂ) (s t w : ℂ) (d a : ℝ) (F : PlaneMap) : Prop where
  unit : UnitSet A
  fst : s∈products A
  snd : t∈products A
  ne : s≠t
  sign : d≠0
  outer : ∀ z∈products A,z≠s → z≠t → d*height s t<d*height s z
  bound : ∀ z∈products A,d*height s z<a
  pole : ‖w‖=1
  square : w^2=s⁻¹
  hor : ∀ x, (F x).re=a*(w*x).re-d*(w*x).im
  ver : ∀ x, (F x).im=(w*x).re

theorem cut_exists (hu : UnitSet A) (hs : s∈products A) (ht : t∈products A)
    (hne : s≠t) (hf : Facing (products A) s t) :
    ∃ (w : ℂ) (d a : ℝ) (F : PlaneMap), Cut A s t w d a F := by
  obtain ⟨d,hd,hh⟩ := hf
  let w := cexp (Complex.log s⁻¹/2)
  have hw : w^2=s⁻¹ := by
    rw [pow_two,show w=cexp (Complex.log s⁻¹/2) from rfl,←exp_add,add_halves,
      exp_log (inv_ne_zero (unit_ne (prod_unit hu _ hs)))]
  have h₁ : ‖w‖=1 := by
    have he := congrArg norm hw
    rw [norm_pow,norm_inv,prod_unit hu _ hs,inv_one] at he
    nlinarith [norm_nonneg w]
  obtain ⟨x,hx,hmax⟩ := (products A).exists_max_image (fun z => d*height s z) ⟨_,ht⟩
  let b := d*height s x+1
  let H := changeAxes b (-d) 1 0 0 0 (by simpa using hd)
  let F := (multiplyBy _ (unit_ne h₁)).trans H
  refine ⟨w,d,b,F,hu,hs,ht,hne,hd,hh,fun z hz => ?_,h₁,hw,?_,?_⟩
  · exact (hmax z hz).trans_lt (lt_add_one _)
  · intro z;simp [F,H,sub_eq_add_neg]
  intro z;simp [F,H]

def scale (s : ℂ) (d a : ℝ) (z : ℂ) : ℝ := if z=s then 0 else 1/(a-d*height s z)

end Turn.Shapes

end Directions
