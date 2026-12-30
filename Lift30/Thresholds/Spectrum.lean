/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Linear
public import Lift30.Thresholds.DropClasses
public import Lift30.Thresholds.FixedPeak
public import Lift30.Thresholds.FixedRational
public import Lift30.Thresholds.FixedBudget

/-!
# The complete general-position direction spectrum over any real subfield
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
open scoped Pointwise
variable {t q p : ℕ} {P : Finset ℂ} {x y a g w : ℂ}
  {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K] {F : PlaneMap}


open Literal

theorem seven : Seven := linear_chief.seven

theorem five : Five := by
  obtain ⟨N,hN⟩ := linear_chief 2 le_rfl
  refine ⟨max N 55002,?_⟩
  intro P hg hn hm
  exact Arithmetic.near_alternatives hg (by omega) (hN P hg (by omega) hm) hm

/-- One finite arithmetic test for two coordinate conventions. The cutoff is
uniform in the real subfield, which can also have infinite degree. -/
theorem all_counts :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ K : IntermediateField ℚ ℝ,
      (FrameCount K n m ↔ FieldCount K n m) ∧
      (FieldCount K n m ↔ ∃ t ∈ Icc 4 (8*n/3), OrderAll n m t ∧ Admissible K t) := by
  obtain ⟨N,hN⟩ := five.all
  refine ⟨max N 3,?_⟩
  intro n m hn K
  obtain ⟨ha,hb⟩ := hN n m (by omega) K
  exact ⟨ha.trans hb.symm,hb.trans (spectrum_bounded (by omega))⟩

theorem all_degrees :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → ∀ d : ℕ,
      (HasCount FrameCount n m d ↔ ∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) ∧
      (HasCount FieldCount n m d ↔ ∃ t, 4≤t ∧ OrderAll n m t ∧ t.totient ≤ 2*d) :=
  five.all_degrees

theorem all_minima :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      OptimalAll n M (degree n M) :=
  five.all_minimum

theorem rational_spectrum :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n →
      (FrameCount ⊥ n m ↔ RationalSpectrum n m) ∧
      (FieldCount ⊥ n m ↔ RationalSpectrum n m) ∧
      (LatticeCount n m ↔
        (2*n≤m+3 ∧ m≤n.choose 2) ∨
        (m+4=2*n ∧ (2∣n ∨ 6∣(n+1))) ∨ (m+6=2*n ∧ 6∣n)) := by
  obtain ⟨N,hN⟩ := five.rational_counts
  refine ⟨N,?_⟩
  intro n m hn
  obtain ⟨ha,hb,hc,_⟩ := hN _ _ hn
  exact ⟨ha,hb,hc⟩

end Directions.BandGap.Lift.Drop
