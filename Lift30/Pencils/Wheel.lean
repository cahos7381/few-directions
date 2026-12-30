/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuBound
public import Lift30.CapLinear
public import Lift30.Incidence.ArbitraryExact

/-!
# Sharp bounded-collinearity thresholds near twice the number of points
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift


open Literal

theorem Wheel.ceiling : Wheel.Ceiling where
  all_bound := fun hh hp ho => Fu.all_bound hh hp ho
  bound := fun hh hp ho => Fu.bound hh hp ho
  loss := fun hm hp ho hd => Fu.loss hm hp ho hd

/-- The cutoff is sharp separately on each parity, for every fixed
collinearity bound at least three. -/
theorem bounded_ellipse (B : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, LineBound P B → N ≤ P.card →
      (slopes P).card + Wheel.threshold B P.card ≤ 2*P.card → EllipseOrCentre P := by
  obtain ⟨N,hN⟩ := bounded_chief 2 B le_rfl
  refine ⟨N+9000000*2^7,?_⟩
  intro P hb hn hm
  rw [card_slopes] at hm
  exact (hN P hb (by omega) (by omega)).sharp Wheel.ceiling hb (by omega) hm

theorem bounded_ellipse_sharp {B r : ℕ} (hb : 3 ≤ B) (hr : r < 2) (N : ℕ) :
    ∃ P : Finset ℂ, N ≤ P.card ∧ P.card % 2 = r ∧ LineBound P B ∧
      (slopes P).card + Wheel.threshold B P.card = 2*P.card + 1 ∧ ¬ EllipseOrCentre P := by
  obtain ⟨P,hn,hr,hb,hm,hp⟩ := Wheel.sharp_exact Wheel.ceiling hb hr N
  exact ⟨P,hn,hr,hb,by rwa [card_slopes],hp⟩

theorem ellipse_or_long_line (k : ℕ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
      (slopes P).card + 19 + 2*(P.card%2) ≤ 2*P.card →
      EllipseOrCentre P ∨ ∃ X ⊆ P, X.card = k ∧ Collinear ℝ (X : Set ℂ) := by
  obtain ⟨N,hN⟩ := line_or_principal 2 k le_rfl
  refine ⟨N+9000000*2^7,?_⟩
  intro P hn hm
  rw [card_slopes] at hm
  rcases hN P (by omega) (by omega) with ha|ha
  · exact Or.inl (ha.parity Wheel.ceiling (by omega) hm)
  exact Or.inr ha

end Directions.BandGap.Lift
