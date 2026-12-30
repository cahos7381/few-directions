/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterGlobal
public import Lift30.Thresholds.FixedUniform
/-!
# Exact minimizers over a given field and under a degree budget
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


/-- The same formula gives the first count for literal coordinates and for
affine realizability. The last equivalence classifies every minimizer. -/
theorem exact_fixed (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (P : Finset ℂ),
      N≤P.card → 4*periodBound K+1<P.card →
      IsLeast {m | FieldCount K P.card m} (fieldMinimum K P.card) ∧
      IsLeast {m | FrameCount K P.card m} (fieldMinimum K P.card) ∧
      (General P ∧ Over K P ∧ (lines P).card=fieldMinimum K P.card ↔
        Catalogue K P (best K P.card)) := by
  obtain ⟨N,hN⟩ := all_catalogue h
  obtain ⟨M,hM⟩ := h.fixed_minimum
  refine ⟨max N M,?_⟩
  intro K hK P hn ht
  have h₃ := best_three K P.card
  have hu := best_le_periodBound K P.card
  have hb : OrderBound K (periodBound K) := fun _ ha => ha.le_periodBound
  refine ⟨(hM P.card (by omega) K (by omega)).1,(hM P.card (by omega) K (by omega)).2,?_⟩
  rw [←hN K _ P _ hb (by omega) ht h₃,fieldMinimum]
  exact and_congr_right (fun _ => and_congr_right fun _ => by omega)

/-- Uniform classification among all coordinate fields of degree at most d,
including those whose maximal admissible order is below the global cap. -/
theorem exact_budget (h : Five) :
    ∃ N, ∀ d, 0<d → ∀ P : Finset ℂ, N≤P.card → 4*cap d+1<P.card →
      IsLeast {m | HasCount FieldCount P.card m d} (2*P.card-budgetSaving d P.card) ∧
      IsLeast {m | HasCount FrameCount P.card m d} (2*P.card-budgetSaving d P.card) ∧
      ∀ (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K], Module.finrank ℚ K≤d →
        (General P ∧ Over K P ∧ (lines P).card=2*P.card-budgetSaving d P.card ↔
          Catalogue K P (budgetSaving d P.card)) := by
  obtain ⟨N,hN⟩ := all_catalogue h
  obtain ⟨M,hM⟩ := h.uniform_minimum
  refine ⟨max N M,?_⟩
  intro d hd P hn ht
  have h₃ := (three_affordable P.card hd).le_saving
  have hu := (saving_affordable P.card hd).le_cap
  obtain ⟨hf,hg,_⟩ := hM P.card (by omega) d hd
  refine ⟨hg,hf,?_⟩
  intro K hK hk
  have hb : OrderBound K (cap d) := fun _ ha => (admissible_eligible hk ha).le_cap
  rw [←hN K _ P _ hb (by omega) ht h₃]
  exact and_congr_right (fun _ => and_congr_right fun _ => by omega)

end Directions.BandGap.Lift.Drop.Gram.Three
