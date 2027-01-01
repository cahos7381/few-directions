/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialAxes
public import Odd31.Even.EvenRows
public import Odd31.Even.EvenGrid

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! The difference between two consecutive quartic sums on an outer row
telescopes to two endpoint contributions. -/

open FamilyKey Complex

variable {r m n i j : ℕ}

def sweep (r i : ℕ) := ∑ j ∈ range r, ((i:ℝ)-j)^4

theorem sweep_step (h : i+1 < (r+1)/2) : sweep r (i+1) < sweep r i := by
  cases r with
  | zero => omega
  | succ r =>
    rw [sweep,sweep,sum_range_succ',sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero,add_sub_add_right_eq_sub]
    apply add_lt_add_right
    have hh : (i:ℝ)+1 < r-i := by
      have he : 2*(i:ℝ)+1 < r := by exact_mod_cast (show 2*i+1<r by omega)
      linarith
    rw [show ((i:ℝ)-r)^4 = ((r:ℝ)-i)^4 by ring]
    exact pow_lt_pow_left₀ hh (by positivity) (by decide)

theorem sweep_inj (hi : i < (r+1)/2) (hj : j < (r+1)/2)
    (he : sweep r i = sweep r j) : i=j := by
  have h : StrictAntiOn (sweep r) (Set.Iio ((r+1)/2)) :=
    strictAntiOn_of_succ_lt (Set.ordConnected_Iio) (fun _ _ _ hs => sweep_step hs)
  exact h.injOn hi hj he

theorem row_sum (r m n : ℕ) (x : ℂ) :
    area (rowModel r m n) 0 x = 2 *
      ((∑ a ∈ halves m n, (det x (a • (1:ℂ)))^4) +
       ∑ j ∈ range r, (det x (spoke (j:ℝ)))^4) := by
  let H := arm (halves m n) ∪ row r
  have he : Disjoint (arm (halves m n)) (row r) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    have := positive_row _ _ hq
    simp at this
  have hs (p : ℂ) (hp : p ∈ H) : 0 < p.im ∨ (p.im = 0 ∧ 0 < p.re) := by
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      simp [Pos.halves m n a ha]
    exact Or.inl (positive_row _ _ hp)
  have hn : 0 ∉ H := by intro h; have := hs _ h; simp at this
  have ht : 0 ∉ H ∪ H.image Neg.neg := by simp [hn]
  have hd : Disjoint H (H.image Neg.neg) := by
    apply disjoint_left.mpr
    intro p hp hh
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    have h₁ := hs _ hp
    have h₂ := hs _ hq
    rw [neg_re,neg_im] at h₁
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> linarith
  rw [area_zero,Atlas.Marks.quartic]
  change ∑ y ∈ insert 0 (H ∪ H.image Neg.neg), det x y^4 = _
  rw [sum_insert ht,sum_union hd,sum_image neg_injective.injOn]
  simp only [det_neg_right,Even.neg_pow (by decide : Even 4)]
  have hz : det x 0 = 0 := by simp [det]
  rw [hz,zero_pow (by decide : 4≠0),zero_add,←two_mul]
  have hu : Function.Injective (fun j : ℕ => spoke (j:ℝ)) := by
    intro i j h
    have e := congrArg Complex.re h
    simpa [spoke] using e
  unfold H
  rw [sum_union he,arm,sum_image (smul_left_injective ℝ (one_ne_zero : (1:ℂ) ≠ 0)).injOn,
    row,sum_image hu.injOn]

theorem outer_area (r m n i : ℕ) :
    area (rowModel r m n) 0 (spoke (i:ℝ)) =
      2 * ((∑ a ∈ halves m n, a^4) + sweep r i) := by
  rw [row_sum]
  simp [det,spoke,sweep,Even.neg_pow (by decide : Even 4)]

theorem inner_area (r m n : ℕ) (a : ℝ) :
    area (rowModel r m n) 0 (a • (1:ℂ)) = 2 * ((r:ℝ)*a^4) := by
  rw [row_sum]
  simp [det,spoke]

theorem outer_inj {x y : ℂ} (hx : x ∈ row ((r+1)/2)) (hy : y ∈ row ((r+1)/2))
    (he : Agree (rowModel r m n) 0 x y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hh := he.2
  rw [outer_area,outer_area] at hh
  have hs : sweep r i = sweep r j := by linarith
  rw [sweep_inj (mem_range.mp hi) (mem_range.mp hj) hs]

end Radial

end Directions.Critical
