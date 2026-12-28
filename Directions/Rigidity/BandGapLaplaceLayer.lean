module

public import Directions.Rigidity.BandGapLaplaceHat

/-!
# Every positive superlevel set of the radial profile is a disk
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


theorem hat_level (hr : 0 < r) (y : ℂ) (ht : 0 < t) (ht' : t ≤ 1) :
    {z : ℂ | t ≤ lapHat r y z} = closedBall y (Real.sqrt ((1-t)*r^2)) := by
  ext z
  have hd : 0 ≤ (1-t)*r^2 := mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _)
  rw [Set.mem_ofPred,lapHat,le_max_iff,or_iff_left ht.not_ge,mem_closedBall,dist_eq_norm,
    Real.le_sqrt (norm_nonneg _) hd]
  rw [le_sub_comm,div_le_iff₀ (sq_pos_of_pos hr)]

theorem hat_layer_volume (hr : 0 < r) (y : ℂ) (ht : 0 < t) (ht' : t ≤ 1) :
    volume.real {z : ℂ | t ≤ lapHat r y z} = (1-t)*r^2*diskArea := by
  rw [hat_level hr y ht ht',Measure.addHaar_real_closedBall volume _ (Real.sqrt_nonneg _),
    Complex.finrank_real_complex,Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg _))]
  rfl

theorem hat_layer_above (r : ℝ) (y : ℂ) (ht : 1 < t) :
    volume.real {z : ℂ | t ≤ lapHat r y z} = 0 := by
  have he : {z : ℂ | t ≤ lapHat r y z} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun z hz => ht.not_ge (le_trans hz (hat_le_one r y z))
  rw [he,measureReal_empty]

end BandGap

end Directions
