import Lift30

/-!
# Independent specializations of the statements of Paper III

From the project root run `lake build Lift30`, followed by
`lake env lean -DautoImplicit=false scripts/CheckPrincipal.lean`.
-/

open Filter Directions Directions.Literal Directions.Arithmetic
open Directions.Arithmetic.Stair Directions.BandGap.Lift
open scoped Topology

namespace PrincipalAudit

/-- The six-point consequence uses a quadratic with a nonzero quadratic
part. The equation may factor and there is no bound on points per line. -/
theorem six {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (slopes P).card ≤ C*P.card →
      ∃ X ⊆ P, X.card = 6 ∧
        ∃ a b c d e f : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
          ∀ z ∈ X, a*z.re^2+b*z.re*z.im+c*z.im^2+d*z.re+e*z.im+f = 0 := by
  obtain ⟨N, hN⟩ := elekes_any hc 6
  refine ⟨N, fun P hn hm => ?_⟩
  obtain ⟨X, hX, hx, he, _⟩ := hN P hn hm
  exact ⟨X, hX, hx, he⟩

/-- In the original coordinate model the second jump gives the interval
from one third to one half of the first plateau height. -/
theorem second_jump (x : ℝ) :
    MapClusterPt x atTop (scaledDegree (5/3)) ↔
      x ∈ Set.Icc (Real.exp (-Real.eulerMascheroniConstant)/6)
        (Real.exp (-Real.eulerMascheroniConstant)/4) := by
  have h := (Rank.Projection.Exclusion.cluster (x := x)
    Directions.BandGap.Lift.exclude (by decide : 0 < 2)).1
  norm_num [edge, level_eq] at h
  exact h

/-- Paper I's complete list of conclusions with the old proof's allowed
margin set to one tenth, using the geometric input of Paper III. -/
theorem classification : ∃ N : ℕ, RimSpectrum.Conclusions (1/10) N := by
  obtain ⟨M, hM⟩ := linear_chief 2 le_rfl
  apply BandGap.Breeze.of_principal (M := M) (by norm_num) le_rfl
  intro P hg hn hm
  apply hM P hg hn
  have hle : ((lines P).card : ℝ) ≤ 2*P.card :=
    hm.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  exact_mod_cast hle

/-- Two tests for the shape of a failure. The second also permits the
three-phase families. The hypotheses refer to the actual direction count. -/
theorem failure_windows :
    ∃ N : ℕ, ∀ P : Finset ℂ, General P → N ≤ P.card →
      (3*(lines P).card < 5*P.card →
        (¬Turn.FitsOrder P (lines P).card ↔ Bands.Old P)) ∧
      (4*(lines P).card < 7*(P.card-1) →
        (¬Turn.FitsOrder P (lines P).card ↔ Bands.Old P ∨ Bands.Triple P)) := by
  obtain ⟨M, hM⟩ := linear_chief 2 le_rfl
  refine ⟨max M 2000, ?_⟩
  intro P hg hn
  have near (h : (lines P).card ≤ 2*P.card) : Bands.NearConic P := by
    obtain ⟨X, hs, hc, hn', _⟩ := hM P hg (by omega) h
    exact ⟨X, hs, hc, by omega⟩
  exact ⟨fun h => Bands.before_five hg (by omega) h (near (by omega)),
    fun h => Bands.window hg (by omega) h (near (by omega))⟩

/-- The fixed field version of the deficit-three classification uses the
proved `Drop.five`, with the size bound retained. -/
theorem deficit_three :
    ∃ N : ℕ, ∀ (K : IntermediateField ℚ ℝ) t (P : Finset ℂ), Drop.OrderBound K t →
      N ≤ P.card → 4*t+1 < P.card →
      (General P ∧ Over K P ∧ (lines P).card+3=2*P.card ↔
        Drop.Gram.Three.ThreeCases K P (Drop.Gram.Three.ThreeStack K)) :=
  Drop.Gram.Three.all_three Drop.five

end PrincipalAudit

#print axioms PrincipalAudit.six
#print axioms PrincipalAudit.second_jump
#print axioms PrincipalAudit.classification
#print axioms PrincipalAudit.failure_windows
#print axioms PrincipalAudit.deficit_three
#print axioms Fraction.sharp_real
#print axioms CapSharp.floors
#print axioms seven_directions
#print axioms Drop.finite_minimum
#print axioms delete_at_five_thirds
#print axioms Drop.sharp_deletion
#print axioms Drop.rational_spectrum
#print axioms Drop.Gram.Three.all_three
