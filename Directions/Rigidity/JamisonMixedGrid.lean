module

public import Directions.Rigidity.Trace27EntropyGrid

/-!
# Convergence of the signed mixed differences on a compact square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}

theorem jamison_grid_point (hu : ContDiff ℝ 2 u)
    (hz : dx u z * dy u z = 0 → dy (dx u) z = 0) :
    Tendsto (fun h => localDiff u z h / h^2) (𝓝[>] (0:ℝ)) (𝓝 (signedMix u z)) :=
  local_diff_limit hu hz

theorem jamison_grid_integral (hu : ContDiff ℝ 2 u) (R : ℝ) :
    Tendsto (fun h => ∫ z in Q R,localDiff u z h/h^2) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in Q R,signedMix u z)) :=
  grid_integral_limit hu R

theorem jamison_grid_integral_le (h : GridBound R M C u) (hu : ContDiff ℝ 2 u) :
    (∫ z in Q R,signedMix u z) ≤ C*M :=
  h.integral hu

end Directions
