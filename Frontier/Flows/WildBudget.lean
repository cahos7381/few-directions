/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildFare

/-!
# Average cost at a uniformly chosen event and rank
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

theorem Sheet.center (S : Sheet B) (w : Tail.Window) (k : ℤ) :
    disp (S.state w).1 0 k = (system B).rank (S.state w) k 0 := by
  change _ = 0 + disp (S.state w).1 (0,0) k
  rw [zero_add]
  rfl

theorem Sheet.total_cost (S : Sheet B) (k : ℤ) :
    ∑ w ∈ box S.points, |disp (S.state w).1 0 k| ≤ |k| * (S.points.card:ℤ)^2 := by
  refine le_trans (b := ∑ j ∈ labels S.points, ∑ i ∈ sites S.points,
    |rank S.points (j+k) i - rank S.points j i|) ?_ (Projection.Raw.budget S.regular _ _)
  rw [box,sum_product]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ranks S.regular j]
  refine sum_congr rfl fun i _ => ?_
  rw [S.center,S.rank_at]
  change |rank S.points (j+k) (S.board.tag (j,rank S.points j i) 0) - rank S.points j i| = _
  have he : S.board.tag (j,rank S.points j i) 0 = i := by
    simpa only [sub_self] using! S.board.tag_rank j (S.board.rank j i) i
  rw [he]

theorem Sheet.fare_sum (S : Sheet B) (k : ℤ) (N : ℕ) :
    ∑ w ∈ box S.points, fare k N (S.state w) ≤ |(k:ℝ)| * (S.points.card:ℝ)^2 := by
  refine (sum_le_sum (g := fun w => (↑|disp (S.state w).1 0 k| : ℝ))
    (s := box S.points) fun w _ => ?_).trans ?_
  · rw [fare_valid (S.valid_state w), ← Int.natCast_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr (min_le_right _ _)
  exact_mod_cast S.total_cost k

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem run_fare (h : Boards P B) (n : ℕ) (k : ℤ) (N : ℕ) :
    (∫ x, fare k N x ∂(run h n : Measure (State B))) ≤ |(k:ℝ)| * |B| := by
  have h₁ := h.count_pos n
  have h₂ : 0 < (P n).card := lt_of_lt_of_le (by decide) (h.large n)
  unfold run lawOn
  erw [integral_sample (box (P n)) (box_pos h n) (sheet h n).state (fare k N)]
  rw [box_card, Nat.cast_mul, inv_mul_le_iff₀ (by positivity)]
  refine ((sheet h n).fare_sum k N).trans ?_
  change |(k:ℝ)| * ((P n).card:ℝ)^2 ≤ _
  calc
    _ = (P n).card * |(k:ℝ)| * (P n).card := by ring
    _ ≤ (P n).card * |(k:ℝ)| * (|B| * count (P n)) :=
      mul_le_mul_of_nonneg_left (h.rate n) (by positivity)
    _ = _ := by ring

theorem Weak.fare_bound (e : Weak h φ ν) (k : ℤ) (N : ℕ) :
    (∫ x, fare k N x ∂(ν : Measure (State B))) ≤ |(k:ℝ)| * |B| := by
  let F : C(State B, ℝ) := ⟨fare k N,continuous_fare k N⟩
  apply le_of_tendsto' (ProbabilityMeasure.tendsto_integral_of_compactSpace F e.tends)
  exact fun n => run_fare h (φ n) k N

end Drawing

end Directions.BandGap.Lift.Rank.Wild
