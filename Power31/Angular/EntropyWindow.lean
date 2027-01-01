/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropySplit
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A consecutive set of individual ranks, including the starting rank. -/
def bar (a n : ℕ) : Finset ℕ := Ico a (a+n)

@[simp] theorem mem_bar {a n i : ℕ} : i ∈ bar a n ↔ a ≤ i ∧ i < a+n := mem_Ico

@[simp] theorem bar_size (a n : ℕ) : (bar a n).card = n := by
  rw [bar,Nat.card_Ico]
  omega

theorem bar_join (a n m : ℕ) : bar a (n+m) = bar a n ∪ bar (a+n) m := by
  ext i
  simp only [mem_bar,mem_union]
  omega

theorem bar_disjoint (a n m : ℕ) : Disjoint (bar a n) (bar (a+n) m) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_bar.mp hi).2.not_ge (mem_bar.mp hj).1

theorem bar_mono {a n m : ℕ} (h : n ≤ m) : bar a n ⊆ bar a m :=
  fun _ hi => mem_bar.mpr ⟨(mem_bar.mp hi).1,(mem_bar.mp hi).2.trans_le (Nat.add_le_add_left h a)⟩

def hits (P : ℕ → Prop) (a n : ℕ) : ℝ := ((bar a n).filter P).card

theorem hits_nonneg (P : ℕ → Prop) (a n : ℕ) : 0 ≤ hits P a n := by
  unfold hits
  positivity

theorem hits_upper (P : ℕ → Prop) (a n : ℕ) : hits P a n ≤ n := by
  unfold hits
  exact_mod_cast (card_filter_le _ _).trans (bar_size a n).le

theorem hits_mono (P : ℕ → Prop) {a n m : ℕ} (h : n ≤ m) : hits P a n ≤ hits P a m :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (bar_mono h)))

theorem hits_join (P : ℕ → Prop) (a n m : ℕ) :
    hits P a (n+m) = hits P a n + hits P (a+n) m := by
  unfold hits
  rw [bar_join,filter_union,card_union_of_disjoint
    ((bar_disjoint _ _ _).mono (filter_subset ..) (filter_subset ..)),Nat.cast_add]

def bias (P : ℕ → Prop) (a n j : ℕ) : ℝ :=
  hits P a j - j / (n:ℝ) * hits P a n

def error (P : ℕ → Prop) (a n : ℕ) :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    (fun j => |bias P a n j|)

variable {a n m j : ℕ} {P : ℕ → Prop}

theorem bias_le (P : ℕ → Prop) (a : ℕ) (h : j ≤ n) :
    |bias P a n j| ≤ error P a n :=
  le_sup' (fun j => |bias P a n j|) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem error_nonneg (P : ℕ → Prop) (a n : ℕ) : 0 ≤ error P a n :=
  (abs_nonneg _).trans (bias_le P a (Nat.zero_le n))

theorem error_le {x : ℝ} (h : ∀ j ≤ n, |bias P a n j| ≤ x) :
    error P a n ≤ x := by
  apply sup'_le
  intro j hj
  exact h j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem error_upper (P : ℕ → Prop) (a n : ℕ) : error P a n ≤ hits P a n := by
  apply error_le
  intro j hj
  have hs : (j:ℝ) / (n:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have h := hits_nonneg P a n
  have hh := mul_le_mul_of_nonneg_right hs h
  have hu := mul_nonneg (show (0:ℝ) ≤ j / (n:ℝ) by positivity) h
  rw [bias,abs_le]
  constructor <;> linarith only [hh,hu,hits_mono P (a:=a) hj,hits_nonneg P a j]

theorem abs_scaled (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : |a*b| ≤ |b| := by
  rw [abs_mul,abs_of_nonneg ha]
  exact mul_le_of_le_one_left (abs_nonneg _) hb

theorem error_split (P : ℕ → Prop) (a : ℕ) (hn : 0 < n) :
    error P a (n+n) ≤ max (error P a n) (error P (a+n) n) +
      |hits P a n - hits P (a+n) n|/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply error_le
  intro j hj
  rcases le_or_gt j n with h|h
  · have he : bias P a (n+n) j = bias P a n j + ((j:ℝ)/n)*
        ((hits P a n - hits P (a+n) n)/2) := by
      rw [bias,bias,hits_join,Nat.cast_add]
      field_simp
      ring
    rw [he]
    apply (abs_add_le ..).trans
    apply add_le_add ((bias_le P a h).trans (le_max_left ..))
    apply (abs_scaled _ _ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast h) hn'.le)).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hi : i ≤ n := by omega
  have he : bias P a (n+n) (n+i) =
      bias P (a+n) n i + (1-(i:ℝ)/n)*((hits P a n - hits P (a+n) n)/2) := by
    simp only [bias,hits_join,Nat.cast_add]
    field_simp
    ring
  rw [he]
  apply (abs_add_le ..).trans
  apply add_le_add ((bias_le P _ hi).trans (le_max_right ..))
  have hs : (i:ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hn'.le
  apply (abs_scaled _ _ (sub_nonneg.mpr hs) (sub_le_self _ (by positivity))).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]

def sqError (P : ℕ → Prop) (a n : ℕ) := (error P a n)^2 / hits P a n

def cost (P : ℕ → Prop) (p : ℝ) (a n : ℕ) := loss (hits P a n) (n*p)

theorem sqError_nonneg (P : ℕ → Prop) (a n : ℕ) : 0 ≤ sqError P a n :=
  div_nonneg (sq_nonneg _) (hits_nonneg ..)

theorem sqError_upper (P : ℕ → Prop) (a n : ℕ) : sqError P a n ≤ hits P a n := by
  rcases (hits_nonneg P a n).eq_or_lt with h|h
  · simp [sqError,←h]
  rw [sqError,div_le_iff₀ h]
  simpa [sq] using pow_le_pow_left₀ (error_nonneg P a n) (error_upper P a n) 2

theorem pay (P : ℕ → Prop) {p : ℝ} (hp : 0 < p) (a : ℕ) (hn : 0 < n) :
    sqError P a (n+n) + 192*cost P p a (n+n) ≤
    (3/4:ℝ)*(sqError P a n + sqError P (a+n) n) +
      192*(cost P p a n+cost P p (a+n) n) := by
  unfold sqError cost
  have hh := error_upper P a (n+n)
  rw [hits_join] at hh
  rw [hits_join,Nat.cast_add,add_mul]
  exact paid_split (hits_nonneg ..) (hits_nonneg ..) (by positivity)
    (error_nonneg ..) hh (error_split _ _ hn)

end Directions.BandGap.Lift.Polar
