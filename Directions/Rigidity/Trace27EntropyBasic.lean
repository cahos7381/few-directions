module

public import Directions.Rigidity.Mantle27Turn

/-!
# Real partial derivatives and the four-corner Euler difference
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical


def Q (R : ℝ) : Set ℂ := {z | |z.re| ≤ R ∧ |z.im| ≤ R}

def dx (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z 1
def dy (u : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ u z I
def lap (u : ℂ → ℝ) (z : ℂ) : ℝ := dx (dx u) z + dy (dy u) z

/-- The negative of four times the local weighted Euler characteristic of
the grid for the superlevel sets of -u. The four input values correspond
to the lower left, lower right, upper left, upper right corners. -/
def gridDiff (a b c d : ℝ) : ℝ :=
  a+b+c+d - 2*(max a b + max a c + max b d + max c d) + 4*max (max a b) (max c d)

def localDiff (u : ℂ → ℝ) (z : ℂ) (h : ℝ) : ℝ :=
  gridDiff (u z) (u (z+h)) (u (z+I*h)) (u (z+h+I*h))

def GridBound (R M C : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ z in Q R, localDiff u z h) ≤ C*M*h^2

end Wolff
end Directions
