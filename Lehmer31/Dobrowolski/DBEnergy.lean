/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBDistance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable [Fintype ι]

private theorem linear_sum (w u : ι → ℝ) :
    (∑ i, ∑ j, w i*w j*u i) = (∑ i, w i)*(∑ i, w i*u i) := by
  simp only [←sum_mul,←mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem diag_sum (w : ι → ℝ) (a : ℝ) :
    (∑ i, ∑ j, w i*w j*(if i=j then a else 0)) = a*(∑ i, (w i)^2) := by
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- A weighted estimate for all pairwise differences. The convention
`Real.log 0 = 0` discards the diagonal for distinct points. -/
theorem energy (w : ι → ℝ) (hw : ∀ i, 0≤w i) (z : ι → ℂ) (hz : Function.Injective z)
    {N : ℝ} (hN : 0<N) (ht : ∑ i, w i=N) :
    (∑ i, ∑ j, w i*w j*Real.log ‖z i-z j‖) ≤
    2*N*(∑ i, w i*Real.log (scale (z i))) + N + (∑ i, (w i)^2)*Real.log N := by
  let ε := N⁻¹
  have he : 0<ε := by unfold ε;positivity
  let u := fun i => Real.log (scale (z i))
  let f := fun i j => Real.log ‖1-(factor ε:ℂ)*fold (z i)*conj (fold (z j))‖
  have hh (i j : ι) : Real.log ‖z i-z j‖ ≤
      u i+u j+ε+f i j+(if i=j then Real.log N else 0) := by
    have h := log_distance he (z i) (z j)
    simpa only [hz.eq_iff,show ε⁻¹=N from inv_inv _] using h
  have hu := kernel_nonpos w (fun i => fold (z i)) (fun i => fold_le _)
    (factor_pos he).le (factor_lt he)
  have hs : (∑ i, ∑ j, w i*w j*Real.log ‖z i-z j‖) ≤
      ∑ i, ∑ j, w i*w j*(u i+u j+ε+f i j+(if i=j then Real.log N else 0)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hh i j) (mul_nonneg (hw i) (hw j))
  have hb : (∑ i, ∑ j, w i*w j*u j)=(∑ i, w i)*(∑ i, w i*u i) := by
    rw [sum_comm,←linear_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (w i)]
  have hc : (∑ i, ∑ j, w i*w j*ε)=N := by
    simp only [←sum_mul,←mul_sum,ht]
    unfold ε
    field_simp
  simp only [mul_add,sum_add_distrib,diag_sum,hb,linear_sum,hc,ht] at hs
  change (∑ i, ∑ j, w i*w j*f i j) ≤ 0 at hu
  change _ ≤ 2*N*(∑ i, w i*u i)+N+(∑ i, (w i)^2)*Real.log N
  linarith

end ComplexGap.Dob


end Directions.Critical
