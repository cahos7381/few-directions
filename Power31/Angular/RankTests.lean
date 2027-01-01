/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.KeyError

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- An interval of consecutive ranks inside another. -/
structure Inside (a n b m : ℕ) : Prop where
  left : a ≤ b
  right : b+m ≤ a+n

variable {a n b m j l i : ℕ} {P : ℕ → Prop} {δ ε : ℝ}

theorem Inside.sub (h : Inside a n b m) : bar b m ⊆ bar a n := by
  intro u hu
  obtain ⟨hl,hr⟩ := mem_bar.mp hu
  exact mem_bar.mpr ⟨h.left.trans hl,hr.trans_le h.right⟩

theorem Inside.size (h : Inside a n b m) : m ≤ n := by have := h.left;have := h.right;omega

theorem Inside.test (h : Inside a n b m) (P : ℕ → Prop) :
    |hits P b m - m/(n:ℝ) * hits P a n| ≤ 2 * error P a n := by
  obtain ⟨hl,hr⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  have he : hits P (a+k) m - m/(n:ℝ)*hits P a n = bias P a n (k+m) - bias P a n k := by
    rw [bias,bias,hits_join,Nat.cast_add]
    ring
  rw [he,two_mul]
  exact (abs_sub ..).trans (add_le_add (bias_le _ _ (by omega)) (bias_le _ _ (by omega)))

theorem interval_test {α : Type*} (Z : Finset α) (z : ℕ → α) (P : α → Prop)
    (hz : ∀ i, z i ∈ Z) (h : Inside a n b m) (hn : 0 < n) :
    |hits (fun i => P (z i)) b m - m/(n:ℝ)*hits (fun i => P (z i)) a n| ≤
      2*((n:ℝ)*err Z z a n) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [err,mul_div_cancel₀ _ hp.ne',hits_sum Z z P hz,hits_sum Z z P hz,mul_sum,
    ←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum fun x _ => h.test (face z x)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => mul_nonneg (by norm_num) (error_nonneg ..))

namespace Side

variable (R : Side)

theorem level_le (a n l : ℕ) :
    discount l * R.errAt l a n ≤ R.discrepancy a n :=
  (disc_summable (f:=fun j => R.errAt j a n) (fun _ => err_nonneg ..)
    (fun _ => err_one ..)).le_tsum l (fun _ _ => mul_nonneg (disc_pos _).le (err_nonneg ..))

def count (l : ℕ) (P : ℂ × ℕ → Prop) (a n : ℕ) :=
  hits (fun i => P (R.key l i)) a n

theorem count_test (P : ℂ × ℕ → Prop) (h : Inside a n b m) (hn : 0 < n) (l : ℕ) :
    discount l * |R.count l P b m - m/(n:ℝ)*R.count l P a n| ≤
      2 * (n:ℝ) * R.discrepancy a n := by
  have ht := interval_test _ _ P (R.key_mem l) h hn
  have hu := mul_le_mul_of_nonneg_left ht (disc_pos l).le
  have hv := mul_le_mul_of_nonneg_left (R.level_le a n l) (show 0 ≤ 2*(n:ℝ) by positivity)
  unfold count
  unfold errAt at hv
  linarith only [hu,hv]

theorem count_upper (P : ℂ × ℕ → Prop) (h : Inside a n b m) (hn : 0 < n)
    (he : 200 * R.discrepancy a n ≤ δ * discount l) (hm : δ*n ≤ m)
    {q : ℝ} (hh : R.count l P a n ≤ q*n) :
    R.count l P b m ≤ (q + 1/100) * m := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ)/n by positivity)
  rw [show m/(n:ℝ)*(q*n) = q*m by field_simp] at hu
  have ht := R.count_test P h hn l
  have hv := mul_le_mul_of_nonneg_left (le_abs_self
    (R.count l P b m - m/(n:ℝ)*R.count l P a n)) (disc_pos l).le
  apply le_of_mul_le_mul_left _ (disc_pos l)
  linarith only [hu,mul_le_mul_of_nonneg_left hu (disc_pos l).le,ht,hv,
    mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right hm (disc_pos l).le]

theorem count_expansion (l : ℕ) (P : ℂ × ℕ → Prop) (a n : ℕ) :
    R.count l P a n =
      ∑ x ∈ R.X, ∑ b ∈ range (2^l), if P (x,b) then R.load a n l x b else 0 := by
  rw [count,hits_sum _ _ P (R.key_mem l),sum_filter,keys,sum_product]
  rfl

end Side

end Directions.BandGap.Lift.Polar
