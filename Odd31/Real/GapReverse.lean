/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapLimit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! The special family of planar tests recovers the reciprocal constant. -/

open MeasureGrowth

theorem tower_test {q C : ℝ} (hq : 1<q) (hi : IsIntegral ℤ q) (hC : 0<C)
    (h : ∀ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) →
      (0:ℂ)∈P → (1:ℂ)∈P → ¬Pattern P 0 1 → (sectionLine P 0 1).card=k → P.card=k+3 →
      (k:ℝ) ≤ C * ((lines P).card-k-1:ℕ) * (1+Real.log (1+k:ℝ))) :
    1 ≤ C * Real.log (mass q) := by
  apply ge_of_tendsto ((ceilingRate_tendsto q).const_mul C)
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨P,k,hp,hx,hy,hs,hk,hr,hl,hu,hd⟩ := Tower.witness_budget hq hn
  exact lower_rate hn hl (tower_upper hi hn hu) hd hC (h P k hp hx hy hs hk hr)

theorem lehmer_of_three (h : ThreeOffGap) : RealLehmer := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨Real.exp (1/C),Real.one_lt_exp_iff.mpr (by positivity),fun q hq hi => ?_⟩
  rw [← Real.le_log_iff_exp_le (mass_positive hi),div_le_iff₀ hC,mul_comm]
  exact tower_test hq hi hC h

end Boundary

end Directions.Critical
