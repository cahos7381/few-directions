/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SlopeTable
public import Power31.Angular.MixBudget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {x y : ℝ} {l m : ℕ}

def bin (l : ℕ) (x : ℝ) : ℕ := ⌊2^l*x⌋₊

theorem bin_lt (l : ℕ) (hx : 0 ≤ x) (hx' : x < 1) : bin l x < 2^l := by
  rw [bin,Nat.floor_lt (by positivity)]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_lt_of_lt_one_right (by positivity) hx'

theorem bin_zero (hx : 0 ≤ x) (hx' : x < 1) : bin 0 x = 0 := by
  have hh := bin_lt 0 hx hx'
  simpa only [pow_zero,Nat.lt_one_iff] using hh

theorem bin_band (l : ℕ) (hx : 0 ≤ x) :
    (bin l x : ℝ) ≤ 2^l*x ∧ 2^l*x < (bin l x : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem bin_close (hx : 0 ≤ x) (hy : 0 ≤ y) (h : bin l x = bin l y) :
    |x-y| ≤ discount l := by
  obtain ⟨ha,hb⟩ := bin_band l hx
  obtain ⟨hc,hd⟩ := bin_band l hy
  rw [h] at ha hb
  rw [discount,one_div,inv_pow,←one_div,le_div_iff₀ (by positivity),
    ←abs_of_pos (show (0:ℝ) < 2^l by positivity),←abs_mul,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem bin_parent (l : ℕ) (hx : 0 ≤ x) : bin (l+1) x / 2 = bin l x := by
  obtain ⟨ha,hb⟩ := bin_band l hx
  obtain ⟨hc,hd⟩ := bin_band (l+1) hx
  rw [pow_succ] at hc hd
  have he : (2:ℝ)*bin l x < bin (l+1) x + (1:ℝ) := by linarith only [ha,hd]
  have hf : (bin (l+1) x : ℝ) < 2*((bin l x:ℝ)+1) := by linarith only [hb,hc]
  have h₁ : 2*bin l x < bin (l+1) x + 1 := by exact_mod_cast he
  have h₂ : bin (l+1) x < 2*(bin l x+1) := by exact_mod_cast hf
  omega

theorem bin_coarser (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : m ≤ l) (h : bin l x = bin l y) :
    bin m x = bin m y := by
  induction l,hm using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact ih (by rw [←bin_parent l hx,←bin_parent l hy,h])

theorem disc_small {r : ℝ} (hr : 0 < r) : ∃ l, discount l < r :=
  exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ)<1)

/-- Rows or columns, marked by dyadic intervals of the opposite velocity. -/
structure Side where
  X : Finset ℂ
  x : ℕ → ℂ
  v : ℕ → ℝ
  mem : ∀ i, x i ∈ X
  bounded : ∀ i, 0 ≤ v i ∧ v i < 1

def Table.rows (T : Table) : Side :=
  ⟨T.X,T.x,fun i => T.v (T.y i),T.left,fun i => T.normY _ (T.right i)⟩

def Table.cols (T : Table) : Side :=
  ⟨T.Y,T.y,fun i => T.v (T.x i),T.right,fun i => T.normX _ (T.left i)⟩

namespace Side

variable (R : Side) {M N : ℕ} {t : ℕ → ℕ} {w : ℕ → ℝ}

def keys (l : ℕ) := R.X ×ˢ range (2^l)
def key (l i : ℕ) := (R.x i,bin l (R.v i))

theorem key_mem (l i : ℕ) : R.key l i ∈ R.keys l :=
  mem_product.mpr ⟨R.mem i,mem_range.mpr (bin_lt l (R.bounded i).1 (R.bounded i).2)⟩

theorem sized (l : ℕ) : (R.keys l).card = R.X.card * 2^l := by rw [keys,card_product,card_range]

def errAt (l : ℕ) := err (R.keys l) (R.key l)
def discrepancy := mix R.errAt

theorem nonneg (a n : ℕ) : 0 ≤ R.discrepancy a n :=
  tsum_nonneg fun _ => mul_nonneg (disc_pos _).le (err_nonneg ..)

theorem budget (hd : 0 < M) {k b : ℕ} (hk : Odd k) (hb : 0 < b)
    (h : Dominates M t w R.x) (ht : Monotone t) (hs : R.X.card ≤ N) (hN : N ≤ b) (d : ℕ) :
    bank M k b d (energy R.discrepancy) ≤
      6176 * (k * ∑ i ∈ range M, toll N t w i) := by
  refine mix_budget R.keys R.key (fun l i _ => R.key_mem l i) hd hk hb
    (fun l => h.refine ?_) ht (fun l => ?_) hN d
  · intro i _ j _ he
    exact congrArg Prod.fst he
  rw [R.sized]
  exact Nat.mul_le_mul_right _ hs

end Side

end Directions.BandGap.Lift.Polar
