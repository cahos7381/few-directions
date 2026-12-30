/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionTriangles

/-!
# Sampling rectangles with a positive density of exchange triangles
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring Wiring.Sectors
open Function

variable {P : ℕ → Finset ℂ} {B : ℝ}

structure Boards (P : ℕ → Finset ℂ) (B : ℝ) : Prop where
  large : ∀ n, 2 ≤ (P n).card
  regular : ∀ n, Clean (P n)
  cap : ∀ n, LineBound (P n) ⌊B⌋₊
  wide : ∀ n, Wide (P n)
  bounded : ∀ n, ∀ x ∈ P n, ‖x‖ ≤ B
  size : Tendsto (fun n => (P n).card) atTop atTop
  triangles : ∃ (L C : ℕ), 0 < C ∧ ∀ᶠ n in atTop,
    count (P n) * (P n).card ≤ C*(triSites (P n) L).card

theorem Boards.count_pos (h : Boards P B) (n : ℕ) : 0 < count (P n) := by
  have := (h.wide n).count_lower (h.regular n)
  have := h.large n
  omega

theorem Boards.count_size (h : Boards P B) : Tendsto (fun n => count (P n)) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [h.size.eventually (eventually_ge_atTop (2*k+1))] with n hn
  have := (h.wide n).count_lower (h.regular n)
  omega

end Directions.BandGap.Lift.Rank.Projection
