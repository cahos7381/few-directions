module

public import Directions.Reduction.FeketeColumns

/-!
# Logarithmic exchange and the finite energy identity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Fekete

open scoped Classical Topology Matrix
open Frost MaxVol Plex Filter MeasureTheory
variable {v x y z : ℂ} {w : ℂ → ℂ} {P A S : Finset ℂ} {l n : ℕ}

theorem Chosen.ratio_pos (h : Chosen v w A S) (hx : x∈S) (hy : y∈A \ S) :
    0<ratio v w S x y := by
  have hp : 0<∏ z∈S.erase x, gap v y z := by
    refine prod_pos fun z hz => gap_pos h.nonreal ?_
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_erase.mp hz).2
  exact mul_pos (div_pos (norm_pos_iff.mpr (h.nonzero _ (mem_sdiff.mp hy).1))
    (norm_pos_iff.mpr (h.nonzero _ (h.sub hx)))) (pow_pos
      (div_pos hp (norm_pos_iff.mpr (jac_ne h.nonreal _ _))) _)

theorem Chosen.log_ratio (h : Chosen v w A S) (hx : x∈S) (hy : y∈A \ S) :
    Real.log (ratio v w S x y) =
     (Real.log ‖w y‖ - Real.log ‖w x‖) +
     2*(Real.log ‖jac S v y‖ - Real.log (gap v y x) - Real.log ‖jac S v x‖) := by
  have hp : 0<∏ z∈S.erase x, gap v y z := by
    refine prod_pos fun z hz => gap_pos h.nonreal ?_
    rintro rfl
    exact (mem_sdiff.mp hy).2 (mem_erase.mp hz).2
  have hh : y≠x := by rintro rfl;exact (mem_sdiff.mp hy).2 hx
  have hy' := (norm_ne_zero_iff.mpr (h.nonzero _ (mem_sdiff.mp hy).1))
  have hx' := (norm_ne_zero_iff.mpr (h.nonzero _ (h.sub hx)))
  have hj := norm_ne_zero_iff.mpr (jac_ne h.nonreal S x)
  have hk : ‖jac S v y‖ = (∏ z∈S.erase x, gap v y z) * gap v y x := by
    rw [jac_mod,erase_eq_of_notMem (mem_sdiff.mp hy).2,prod_erase_mul _ _ hx]
  rw [ratio,Real.log_mul (div_ne_zero hy' hx') (pow_ne_zero _ (div_ne_zero hp.ne' hj)),
    Real.log_div hy' hx',Real.log_pow,Real.log_div hp.ne' hj,hk,
    Real.log_mul hp.ne' (gap_pos h.nonreal hh).ne']
  push_cast
  ring

theorem Chosen.log_score (h : Chosen v w A S) (n : ℕ) :
    Real.log (score v w S) / (n:ℝ)^2 =
      pairEnergy n S S v + average n S (fun x => Real.log ‖w x‖/(n:ℝ)) := by
  have hw (x) (hx : x∈S) := norm_ne_zero_iff.mpr (h.nonzero x (h.sub hx))
  have hj (x) := norm_ne_zero_iff.mpr (jac_ne h.nonreal S x)
  have hm (x) (hx : x∈S) : Real.log (‖w x‖ * ‖jac S v x‖) =
      Real.log ‖w x‖ + Real.log ‖jac S v x‖ :=
    Real.log_mul (hw x hx) (hj x)
  rw [score,Real.log_prod (fun x hx => mul_ne_zero (hw x hx) (hj x)),sum_congr rfl hm,
    sum_add_distrib]
  unfold pairEnergy Frost.average
  simp only [←sum_div]
  ring

end Fekete

end Directions
