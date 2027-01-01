/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGReverse
public import Lehmer31.Fixed.CGFixed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A geometric equivalence for Lehmer's original problem.

The points range over the complex affine plane, and the off-line set
may be arbitrary. A single normalized triangle already suffices in
the reverse implication. -/

theorem direction_iff_lehmer : DirectionGap ↔ Lehmer :=
  ⟨fun h => lehmer_of_triangle (restrict_direction h),direction_of_lehmer⟩

theorem triangle_iff_lehmer : TriangleGap ↔ Lehmer :=
  ⟨lehmer_of_triangle,fun h => restrict_direction (direction_of_lehmer h)⟩

theorem affine_iff_lehmer : AffineGap ↔ Lehmer :=
  ⟨fun h => direction_iff_lehmer.mp (direction_of_affine h),affine_of_lehmer⟩

theorem growth_iff_lehmer : BinaryGrowth ↔ Lehmer :=
  ⟨fun h => affine_iff_lehmer.mp (affine_of_growth h),
    fun h => growth_of_bound (lehmer_nontorsion h)⟩

theorem reduction : DirectionGap ↔ TriangleGap :=
  direction_iff_lehmer.trans triangle_iff_lehmer.symm

open Polynomial in
theorem direction_iff_mahler_measure :
    DirectionGap ↔ ∃ b : ℝ, 1 < b ∧ ∀ p : ℤ[X], p ≠ 0 →
      1 < (p.map (algebraMap ℤ ℂ)).mahlerMeasure →
      b ≤ (p.map (algebraMap ℤ ℂ)).mahlerMeasure :=
  direction_iff_lehmer.trans lehmer_iff_mahler_measure

open Polynomial in
theorem triangle_iff_mahler_measure :
    TriangleGap ↔ ∃ b : ℝ, 1 < b ∧ ∀ p : ℤ[X], p ≠ 0 →
      1 < (p.map (algebraMap ℤ ℂ)).mahlerMeasure →
      b ≤ (p.map (algebraMap ℤ ℂ)).mahlerMeasure :=
  triangle_iff_lehmer.trans lehmer_iff_mahler_measure

end ComplexGap

end Directions.Critical
