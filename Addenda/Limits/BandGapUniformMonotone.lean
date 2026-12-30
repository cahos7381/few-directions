module

public import Directions.Reduction.BandGapCloudReduction

/-!
# Monotone constants for a uniform disk estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

/-- A larger constant and a smaller positive exponent only weaken the disk estimate. -/
theorem disk_weaken (h : Frost.DiskCount P C α)
    (hd : 1 ≤ D) (hcd : C ≤ D) (hb : 0 < β) (hba : β ≤ α) :
    Frost.DiskCount P D β := by
  intro z r hr
  rcases le_total r 1 with h₁|h₁
  · have ha := hb.trans_le hba
    have he := Real.rpow_le_rpow_of_exponent_ge_of_imp hr h₁ hba
      (fun _ h => (ha.ne' h).elim)
    refine (h z r hr).trans (max_le_max le_rfl ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcd (Nat.cast_nonneg _))
      he (by positivity) (by positivity)
  have hh : (((P.filter fun p => ‖p-z‖ ≤ r).card):ℝ) ≤ P.card := by
    exact_mod_cast card_filter_le P (fun p => ‖p-z‖ ≤ r)
  refine hh.trans (le_max_of_le_right ?_)
  have hp := Real.one_le_rpow h₁ hb.le
  calc
    (P.card:ℝ) = 1 * P.card * 1 := by ring
    _ ≤ D * P.card * r^β := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) hp zero_le_one (by positivity)

def tolerance (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := Nat.one_div_pos_of_nat

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end BandGap

end Directions
