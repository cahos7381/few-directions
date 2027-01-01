/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapForward
public import Odd31.Real.GapReverse

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Equivalence with Lehmer's problem restricted to positive real roots.
No positive solution of any of these conjectures is assumed. -/

open MeasureGrowth

theorem log_gap_iff_real_lehmer : LogGap ↔ RealLehmer :=
  ⟨fun h => lehmer_of_three (specialize_gap h),log_gap_of_lehmer⟩

theorem three_off_iff_real_lehmer : ThreeOffGap ↔ RealLehmer :=
  ⟨lehmer_of_three,fun h => specialize_gap (log_gap_of_lehmer h)⟩

theorem binary_growth_iff_real_lehmer : BinaryGrowth ↔ RealLehmer :=
  ⟨fun h => log_gap_iff_real_lehmer.mp (log_gap_of_exponential h),exponential_of_lehmer⟩

theorem reduction_to_three : LogGap ↔ ThreeOffGap :=
  log_gap_iff_real_lehmer.trans three_off_iff_real_lehmer.symm

end Boundary

end Directions.Critical
