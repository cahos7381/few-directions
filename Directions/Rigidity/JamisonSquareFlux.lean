module

public import Directions.Rigidity.Mantle27BoxFlux
public import Directions.Rigidity.Mantle27Neighbor

/-!
# Uniform increasing neighbors and boundary flux on a square
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff Filter MeasureTheory
open scoped Classical Topology
variable {n i j : ℕ} {M C B R a b h t x y : ℝ} {u f g : ℂ → ℝ} {z : ℂ}

theorem jamison_square_neighbors (_hR : 0 < R) (hu : ContDiff ℝ 2 u)
    (hl : ∀ z ∈ Q (R+2), 0 < lap u z) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ z ∈ Q (R+2),
      u z < u (z-h) ∨ u z < u (z+h) ∨ u z < u (z-I*h) ∨ u z < u (z+I*h) :=
  neighbor_gain _hR hu hl

theorem jamison_square_flux_x (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (h : ∀ z ∈ Q R, |f z| ≤ M) : |∫ z in Q R, dx f z| ≤ 4*R*M :=
  flux_dx hR hf h

theorem jamison_square_flux_y (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (h : ∀ z ∈ Q R, |f z| ≤ M) : |∫ z in Q R, dy f z| ≤ 4*R*M :=
  flux_dy hR hf h

end Directions
