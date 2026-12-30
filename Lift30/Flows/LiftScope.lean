/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftFan

/-!
# Uniform label bounds on separated velocity cells
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ}
  {n m N B C H : ℕ} {i j a b d e : ℤ} {Q F : ℤ → ℂ}


theorem axis_bound (hi : i ∈ Tail.axis n) : |(i:ℝ)| ≤ n := by
  rw [Tail.axis,mem_Icc,← abs_le] at hi
  exact_mod_cast hi

theorem in_axis (hi : |(i:ℝ)| ≤ n) : i ∈ Tail.axis n := by
  rw [Tail.axis,mem_Icc,← abs_le]
  exact_mod_cast hi

theorem axis_sub (h : n ≤ N) : Tail.axis n ⊆ Tail.axis N :=
  fun _ hi => in_axis ((axis_bound hi).trans (by exact_mod_cast h))

theorem ratio_bound {a b x y : ℝ} (he : a-b = x*y) (hd : δ < |y|) (hδ : 0 < δ) :
    |x| ≤ (|a|+|b|)/δ := by
  rw [le_div_iff₀ hδ]
  calc
    _ ≤ |x| * |y| := by gcongr
    _ = |a-b| := by rw [he,abs_mul]
    _ ≤ _ := abs_sub _ _

def Scope (g : Tail.Grid ℤ) (v z c : ℤ → ℝ) (δ : ℝ) (n N C : ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ Tail.axis n → j ∈ Tail.axis n →
    gap δ (marks v z i) (marks v z j) → g.hit i j ∈ Tail.axis N ∧ |c (g.hit i j)| ≤ C

theorem Row.scope (h : Row g v u τ z c) (hδ : 0 < δ) :
    ∃ W C : ℕ, 0 < W ∧ ∀ᶠ n in atTop, Scope g v z c δ n (W*n) C := by
  obtain ⟨M,hM⟩ := h.bounded
  obtain ⟨p,hp,_⟩ := h.pre.first.bounds
  obtain ⟨q,_,hq⟩ := h.pre.second.bounds
  obtain ⟨C,hC⟩ := exists_nat_gt ((M+M)/δ)
  obtain ⟨W,hW⟩ := exists_nat_gt (2*(6/δ)+1)
  have hwp : 0 < (W:ℝ) := lt_trans (by positivity) hW
  refine ⟨W,C,by exact_mod_cast hwp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop p),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop q)] with n hp' hq' i j hi hj hgap
  have hne := apart hδ hgap
  have hd : δ < |v j-v i| := hgap
  constructor
  · apply in_axis
    have hu : |u j| + |u i| ≤ 6*n := by
      linarith only [hp i,hp j,axis_bound hi,axis_bound hj,hp']
    have ht := ratio_bound (h.pre.hit _ _ hne) hd hδ
    calc
      _ ≤ 2*|τ (g.hit i j)| + q := hq _
      _ ≤ 2*(6*n/δ)+(n:ℝ) := by gcongr; exact ht.trans (by gcongr)
      _ = (2*(6/δ)+1)*n := by ring
      _ ≤ (↑(W*n):ℝ) := by rw [Nat.cast_mul];gcongr
  refine (ratio_bound (h.heights _ _ hne) hd hδ).trans (le_trans ?_ hC.le)
  exact div_le_div_of_nonneg_right (add_le_add (hM j) (hM i)) hδ.le

end Directions.BandGap.Lift.Incidence
