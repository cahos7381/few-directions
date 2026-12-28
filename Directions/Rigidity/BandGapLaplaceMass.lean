module

public import Directions.Rigidity.BandGapLaplaceLayer

/-!
# Exact total planar mass of the quartic smoothing Laplacian
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


variable {S T : Set ℂ} {t u : ℝ}


theorem hat_mass (hr : 0 < r) (y : ℂ) :
    (∫ z, lapHat r y z) = (1/2 : ℝ)*r^2*diskArea := by
  have ht : ∫ t in Set.Ioc (0:ℝ) 1, (1-t) = (1/2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t:ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    norm_num
  rw [(hat_integrable hr y).integral_eq_integral_meas_le (ae_of_all _ (hat_nonneg r y))]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self) (by
      intro t ht
      exact hat_layer_above r y (lt_of_not_ge fun h => ht.2 ⟨ht.1,h⟩))]
  rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun t : ℝ => (1-t)*r^2*diskArea)
    (fun _ ht => hat_layer_volume hr y ht.1 ht.2),integral_mul_const,integral_mul_const,ht]

theorem soft_lap_nonnegative (r : ℝ) (z : ℂ) : 0 ≤ softLap r z := by
  unfold softLap
  exact mul_nonneg (by positivity) (le_max_right _ _)

theorem soft_lap_integrable (hr : 0 < r) (y : ℂ) :
    Integrable (fun z => softLap r (z-y)) := by
  exact (hat_integrable hr y).const_mul (4/r^2)

theorem soft_lap_mass (hr : 0 < r) (y : ℂ) :
    (∫ z, softLap r (z-y)) = 2 * diskArea := by
  change (∫ z, (4/r^2)*lapHat r y z) = _
  rw [integral_const_mul,hat_mass hr]
  field_simp
  ring

end BandGap

end Directions
