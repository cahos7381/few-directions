/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Index.FieldSteps

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace FieldCosts

/-! The additional cubic class over every real subfield. -/

open Polynomial IntermediateField Module ShortAsym
variable {K : RealField} {x : ℝ}

theorem cubic_unique (hx : x^3=x^2+1) : x=h := by
  have hx' : 1<x := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr hn)]
  have hh : 1<h := by linarith [cubic.1]
  have ht : 0 < x^2+x*h+h^2-x-h := by nlinarith
  have he : (x-h)*(x^2+x*h+h^2-x-h)=0 := by nlinarith [h_cubic]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ht.ne')

private theorem cubic_deg (K : RealField) :
    (X^3-(X^2+1) : K[X]).natDegree = 3 := by
  have ht := Polynomial.natDegree_cubic (b:=(-1:K)) (c:=0) (d:=-1) (one_ne_zero (α:=K))
  rw [show (X^3-(X^2+1) : K[X]) = C (1:K)*X^3+C (-1:K)*X^2+C 0*X+C (-1:K) by
    simp only [map_one,map_neg,map_zero];ring]
  exact ht

theorem cubic_step (hn : h ∉ K) :
    finrank ℚ (step K h) = finrank ℚ K * 3 := by
  let f := (X^3-(X^2+1) : K[X])
  have hm : f.Monic := by
    apply monic_X_pow_sub
    apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_X_pow,degree_one]
    norm_num
  have he : aeval h f=0 := by simp [f,h_cubic]
  have hi : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show f.natDegree=3 from cubic_deg K];decide
    intro y hy
    have hy' : y^3=y^2+1 := by simpa [f,Polynomial.IsRoot,sub_eq_zero] using hy
    have hreal : (y:ℝ)^3 = (y:ℝ)^2+1 := congrArg (fun z : K => (z:ℝ)) hy'
    exact hn (cubic_unique hreal ▸ y.property)
  rw [step_degree (show IsIntegral K h from ⟨f,hm,he⟩),
    ←minpoly.eq_of_irreducible_of_monic hi he hm]
  exact congrArg (finrank ℚ K * ·) (cubic_deg K)

theorem cubic_dvd (hh : h ∈ K) : 3 ∣ finrank ℚ K := by
  have hle : step ⊥ h ≤ K := step_le.mpr ⟨bot_le,hh⟩
  have hd := finrank_dvd_of_le_right hle
  simpa [cubic_step h_notMem_bot,IntermediateField.finrank_bot] using hd

end FieldCosts

end Directions.Critical
