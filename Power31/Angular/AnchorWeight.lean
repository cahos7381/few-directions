/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SliceTest

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- The number of bins and the discount are charged only after the
velocity resolution has been fixed. -/
def binFactor (l : ℕ) : ℝ := 100 * (2:ℝ)^l
def anchorCost (l : ℕ) := 100 * binFactor l / discount l
def ratioCap (l : ℕ) (H : ℝ) := 1000 * binFactor l * H

theorem binFactor_pos (l : ℕ) : 0 < binFactor l := by unfold binFactor;positivity
theorem anchorCost_pos (l : ℕ) : 0 < anchorCost l :=
  div_pos (mul_pos (by norm_num) (binFactor_pos _)) (disc_pos _)
theorem ratioCap_pos (l : ℕ) {H : ℝ} (hH : 1 ≤ H) : 0 < ratioCap l H :=
  mul_pos (mul_pos (by norm_num) (binFactor_pos _)) (zero_lt_one.trans_le hH)

namespace Table

def zone (T : Table) (l i : ℕ) := T.rows.flag l (T.x i) (bin l (T.v (T.y i)))
def volume (T : Table) (a n l i : ℕ) := hits (T.zone l i) a n
def ratio (T : Table) (a n l i j : ℕ) := T.volume a n l j / T.volume a n l i

def across (T : Table) (j k : ℕ) := T.idx (T.x j) (T.y k)

variable {T : Table} {a n l i j k k' : ℕ} {H : ℝ}

theorem across_spec (T : Table) (j k : ℕ) :
    T.across j k ∈ range T.M ∧ T.x (T.across j k) = T.x j ∧ T.y (T.across j k) = T.y k :=
  T.spec (T.left j) (T.right k)

theorem across_rect (T : Table) (hy : T.y i = T.y j) (hx : T.x k = T.x i) :
    (T.v (T.y k) - T.v (T.x j)) * (T.f (T.across j k) - T.f i) =
      (T.v (T.y i) - T.v (T.x j)) * (T.f j - T.f i) +
      (T.v (T.y k) - T.v (T.x i)) * (T.f k - T.f i) := by
  have hf := T.formula (T.left j) (T.right k)
  have hf' := T.slope j
  rw [←hy] at hf'
  have hg := T.slope k
  rw [hx] at hg
  unfold across
  linarith only [T.slope i,hf,hf',hg]

theorem zone_iff (T : Table) (l i k : ℕ) :
    T.zone l i k ↔ T.x k = T.x i ∧ bin l (T.v (T.y k)) = bin l (T.v (T.y i)) :=
  T.rows.flag_iff ..

theorem zone_zero (T : Table) (i k : ℕ) : T.zone 0 i k ↔ T.x k = T.x i := by
  rw [T.zone_iff,bin_zero (T.normY _ (T.right k)).1 (T.normY _ (T.right k)).2,
    bin_zero (T.normY _ (T.right i)).1 (T.normY _ (T.right i)).2]
  simp

theorem zone_close (h : T.zone l i k) :
    |T.v (T.y k) - T.v (T.y i)| ≤ discount l :=
  bin_close (T.normY _ (T.right k)).1 (T.normY _ (T.right i)).1 ((T.zone_iff ..).mp h).2

theorem volume_le (T : Table) (a n l i : ℕ) :
    T.volume a n l i ≤ T.rows.degree a n (T.x i) :=
  hits_imp fun _ _ h => ((T.zone_iff ..).mp h).1

theorem Pair.lower (h : T.Pair a n l H i j) :
    n*(1/T.X.card:ℝ)/1000 ≤ binFactor l * T.volume a n l i :=
  h.ready.1.1.trans h.ready.2.2

theorem Pair.upper (h : T.Pair a n l H i j) :
    T.volume a n l i ≤ H*(n*(1/T.X.card:ℝ)) :=
  (T.volume_le ..).trans h.ready.1.2

theorem Pair.vol_pos (h : T.Pair a n l H i j) : 0 < T.volume a n l i := by
  have h₁ := T.posX
  have h₂ := h.sample.pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h.lower) (binFactor_pos _).le

theorem Pair.ratio_pos (h : T.Pair a n l H i j) : 0 < T.ratio a n l i j :=
  div_pos h.swap.vol_pos h.vol_pos

theorem Pair.ratio_le (h : T.Pair a n l H i j) : T.ratio a n l i j ≤ ratioCap l H := by
  rw [ratio,div_le_iff₀ h.vol_pos,ratioCap]
  have hh : 0 ≤ H := zero_le_one.trans h.sample.cap
  linarith only [h.swap.upper,mul_le_mul_of_nonneg_left h.lower hh]

theorem Pair.unit (h : T.Pair a n l H i j) :
    T.ratio a n l i j * T.ratio a n l j i = 1 := by
  have hp := h.vol_pos
  have hp' := h.swap.vol_pos
  unfold ratio
  field_simp

theorem Pair.defect (h : T.Pair a n l H i j) :
    T.rows.defect a n (T.x i) ≤
      100 * T.E a n * (binFactor l * T.volume a n l i) :=
  h.ready.2.1.trans (mul_le_mul_of_nonneg_left h.ready.2.2
    (mul_nonneg (by norm_num) (T.E_nonneg ..)))

theorem Pair.error (h : T.Pair a n l H i j) :
    Polar.error (T.zone l i) a n ≤ anchorCost l * T.E a n * T.volume a n l i := by
  have hb := (mem_product.mp (T.rows.key_mem l i)).2
  have hu := (T.rows.error_le_defect a n l (T.x i) hb).trans h.defect
  apply le_of_mul_le_mul_left _ (disc_pos l)
  refine hu.trans (le_of_eq ?_)
  have hp := disc_pos l
  unfold anchorCost
  field_simp

end Table

end Directions.BandGap.Lift.Polar
