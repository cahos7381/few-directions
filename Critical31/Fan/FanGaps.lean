/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.OrderedFan
public import Critical31.Rational.CriticalRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- Raw equality in every gap before the alternating normalization. -/
structure FanGaps {P : Finset ℂ} (C : OrderedFan P) : Prop where
  sat : ∀ i : ℤ, ∃ V,
    Saturated (radii P (C.e i)) (radii P (-C.e (i+1))) V ∧
    Saturated (radii P (-C.e i)) (radii P (C.e (i+1))) V
  gap : ∀ (i : ℤ) (w : ℂ), code w ∈ codes P → 0 < det (C.e i) w →
    0 < det w (C.e (i+1)) →
    ∃ a ∈ radii P (C.e i), ∃ b ∈ radii P (-C.e (i+1)),
    ∃ r : ℝ, 0 < r ∧ w = r • (a • C.e i + b • C.e (i+1))

end Directions.Critical
