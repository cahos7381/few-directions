module

public import Directions.Reduction.BearingMoving
public import Directions.Reduction.JamisonSignedPoles

/-!
# The same-sign direction integral as a difference of two interaction energies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}

theorem project_diff (v y x : ℂ) : project v (y-x) = project v y - project v x := by
  simp only [project,sub_re,sub_im,ofReal_sub]
  ring

theorem project_at_I (x : ℂ) : project I x = x * I := by
  apply Complex.ext <;> simp [project]

theorem gap_one (x y : ℂ) : gap I x y = ‖x-y‖ := by
  rw [gap,←project_diff,project_at_I,norm_mul,norm_I,mul_one]

theorem kernel_delta (hv : v.im≠0) (hx : x≠y) :
    kernel v (code (x-y)) = Real.log (gap v x y) - Real.log (gap I x y) := by
  rw [kernel,form_code _ (sub_ne_zero.mpr hx),norm_div,norm_conj,project_diff,gap_one,
    Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((Plex.injective hv).ne hx))) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]
  rfl

theorem pairs_erase (P : Finset ℂ) (f : ℂ × ℂ → ℝ) :
    (∑ e ∈ P.offDiag, f e) = ∑ x∈P, ∑ y∈P.erase x, f (x,y) := by
  have he : P.offDiag = (P ×ˢ P).filter fun e => e.2≠e.1 := by ext;simp [and_assoc,ne_comm]
  rw [he,sum_filter,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [←filter_ne',sum_filter]

theorem jac_log (hv : v.im≠0) (P : Finset ℂ) (x : ℂ) :
    Real.log ‖jac P v x‖ = ∑ y∈P.erase x, Real.log (gap v x y) := by
  rw [jac_mod,Real.log_prod (fun _ hy => (gap_pos hv (mem_erase.mp hy).1.symm).ne')]

theorem pair_log (hp : Regular P) (hv : v.im≠0) (n : ℕ) :
    (∑ e ∈ P.offDiag, kernel v (wrap (slope e.1 e.2))) / (n:ℝ)^2 =
      pairEnergy n P P v - pairEnergy n P P I := by
  rw [pairs_erase]
  have he (x : ℂ) (hx : x∈P) :
      (∑ y∈P.erase x, kernel v (wrap (slope x y))) =
        Real.log ‖jac P v x‖ - Real.log ‖jac P I x‖ := by
    rw [jac_log hv,jac_log (by simp),←sum_sub_distrib]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    rw [Jet.code_on (hp.re_ne hx hy hne.symm),code_sub_swap,kernel_delta hv hne.symm]
  rw [sum_congr rfl he,sum_sub_distrib]
  unfold pairEnergy Frost.average
  simp only [← sum_div]
  ring

end Bearing

end Directions
