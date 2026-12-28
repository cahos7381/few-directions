module

public import Directions.Occupancy.Chart

/-!
# Gradient of a quartic logarithmic smoothing with source-dependent radius
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Filter Metric
open scoped Topology

variable {z w h a b x y p : ℂ} {r R A B C D δ ε d : ℝ}
variable {E : Set ℂ}


/-- Gradient kernel of the quartic interior logarithmic potential. -/
def softCauchy (s : ℝ) (h : ℂ) : ℂ :=
  if ‖h‖ ≤ s then conj h * ((2/s^2 - ‖h‖^2/s^4 : ℝ) : ℂ) else h⁻¹

def s (ε : ℝ) (E : Set ℂ) (y : ℂ) := max ε (infDist y E / 2)

end BandGap

end Directions
