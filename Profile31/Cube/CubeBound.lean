/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Cube.CubeEdge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Cube

/-! The sharp induced-edge inequality. Each internal edge is counted
at both of its endpoints. -/

open Real

variable {ι : Type} {A : Finset ℂ} {e : ℕ}

theorem induced (S : Finset ι) (C : Finset (ι → Bool)) :
    (∑ i∈S, ((edges C i).card:ℝ))*log 2 ≤ (C.card:ℝ)*log C.card := by
  induction S using Finset.induction_on generalizing C with
  | empty =>
    rw [sum_empty,zero_mul]
    rcases Nat.eq_zero_or_pos C.card with h|h
    · simp [h]
    exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast h))
  | @insert i S hi ih =>
    let L := side C i false
    let R := side C i true
    have ha : ((edges C i).card:ℝ) ≤ 2*L.card := by exact_mod_cast cross_bound C i false
    have hb : ((edges C i).card:ℝ) ≤ 2*R.card := by exact_mod_cast cross_bound C i true
    have hc : (L.card:ℝ)+R.card = C.card := by exact_mod_cast side_sum C i
    have hp := split_bound (Nat.cast_nonneg L.card) (Nat.cast_nonneg R.card) ha hb
    rw [hc] at hp
    have he : ∑ j∈S, ((edges C j).card:ℝ) =
        ∑ j∈S, (((edges L j).card:ℝ) + (edges R j).card) := by
      apply sum_congr rfl
      intro j hj
      exact_mod_cast parts C i j (fun he => hi (he ▸ hj))
    rw [sum_insert hi,he,sum_add_distrib]
    linarith only [ih L,ih R,hp]

end Cube

end ComplexGap

end Directions.Critical
