/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalConverse
public import Critical31.Spokes.CentrexPolygon

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The four families in the odd direction-critical conjecture. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

/-- Explicit affine models, including all degenerate endpoints that remain noncollinear. -/
def FourFamilies (P : Finset ℂ) := LinearFamilies P ∨ PolygonWithCenter P

theorem FourFamilies.critical (h : FourFamilies P) : Critical P :=
  h.elim LinearFamilies.critical PolygonWithCenter.critical

theorem polygon_or_linear_critical (h : PolygonWithCenter P ∨ Bipencil P ∨
    ExponentialCross P ∨ Tricolumnar P) : Critical P :=
  h.elim PolygonWithCenter.critical LinearFamilies.critical

theorem central_four_iff (ho : Balanced P o) (v : ℂ) (hv : 10000 ≤ (rayPts P o v).card) :
    Critical P ↔ FourFamilies P :=
  ⟨fun h => Or.inl (h.central_models ho v hv),FourFamilies.critical⟩

end Directions.Critical
