/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Symbolic.CertMixedEnd
public import Critical31.Graph.CriticalMixed
public import Critical31.CentrexFamilies
public import Critical31.Grid.SevenEnd
public import Critical31.Geometry.CriticalEndpoints

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

variable {P : Finset ℂ} {N : ℕ}

/-- Classification of odd direction-critical point sets, with explicit models. -/
theorem jamison (hw : 50 ≤ P.card) : Critical P ↔ FourFamilies P :=
  critical_iff_four_families mixedSymbolic mixedGraph hw

/-- The statement using the number of distinct unoriented lines through zero
parallel to differences of distinct points. -/
theorem jamison_explicit (hn : 50 ≤ P.card) (ho : Odd P.card)
    (hp : ¬Collinear ℝ (P : Set ℂ)) :
    (lines P).card = P.card - 1 ↔
      PolygonWithCenter P ∨ Bipencil P ∨ ExponentialCross P ∨ Tricolumnar P := by
  constructor
  · intro h
    exact ((jamison hn).mp ⟨hp,ho,h.le⟩).symm
  intro h
  have ht := (polygon_or_linear_critical h).count_add_one
  omega

/-- Characterization of all valid cutoffs. -/
theorem jamison_cutoff :
    (∀ P : Finset ℂ, N ≤ P.card → (Critical P ↔ FourFamilies P)) ↔ 50 ≤ N := by
  constructor
  · exact fun h => four_families_cutoff_ge_fifty fun Q hQ => (h Q hQ).mp
  exact fun h _ hn => jamison (h.trans hn)

end Directions.Critical
