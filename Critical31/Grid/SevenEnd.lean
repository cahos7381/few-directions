/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Grid.SevenBound
public import Critical31.Grid.SevenCover
public import Lift30.Incidence.CapSharpCenter

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open BandGap.Lift

namespace Seven

theorem critical : Critical grid := by
  refine ⟨noncol,⟨24,?_⟩,?_⟩
  · rw [card];rfl
  rw [card]
  exact upper

theorem directions : (lines grid).card = 48 := by
  have hh := critical.count_add_one
  rw [card] at hh
  omega

theorem outside : ¬FourFamilies grid := by
  rintro (h|h)
  · have hh := h.size_le bound
    rw [card] at hh
    omega
  obtain ⟨o,ho,hg⟩ := h.deletion
  have he := (LineBound.of_general hg).insert_point o
  rw [insert_erase ho] at he
  exact not_three he

end Seven

/-- The classical 7 × 7 square is a sharpness example for the conjectured
cutoff at 50 in the classification of odd slope-critical configurations. -/
theorem seven_square :
    Seven.grid.card = 49 ∧ (lines Seven.grid).card = 48 ∧ Critical Seven.grid ∧
    ¬FourFamilies Seven.grid :=
  ⟨Seven.card,Seven.directions,Seven.critical,Seven.outside⟩

/-- No classification by the four families can start below 50. -/
theorem four_families_cutoff_ge_fifty {N : ℕ}
    (h : ∀ P : Finset ℂ, N ≤ P.card → Critical P → FourFamilies P) : 50 ≤ N := by
  by_contra! hn
  exact Seven.outside (h _ (by rw [Seven.card];omega) Seven.critical)

end Directions.Critical
