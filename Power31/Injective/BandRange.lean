/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ClassSmall

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

open Directions.LatticeGap

theorem compare {s t u v : ℝ} (he : |s-t| ≤ v) (h : |s| ≤ u) : |t| ≤ u+v := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp h]

theorem time_range (hx : Normal x) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℤ, |time x t| ≤ C*n → |(t:ℝ)| ≤ (C+1)*n := by
  filter_upwards [hx.time_growth.uniform C one_pos] with n hn t ht
  exact (compare (hn t (.inr ht)) ht).trans (by rw [add_mul])

theorem height_aux (ha : 0 < L) (p : people x L) :
    |position x p| = L * |high x L p| := by
  rw [high,abs_div,abs_of_pos ha,mul_div_cancel₀ _ ha.ne']

theorem coefficient (ha : 0 < L) (t : ℤ) (p : people x L) :
    current x t p = L*(high x L p-time x t*along x L p) := by
  rw [current,high,along]
  field_simp

theorem carried {C : ℝ} (ha : 0 < L) {t : ℤ}
    (hp : |high x L p| ≤ C*n) (ht : |time x t| ≤ C*n) :
    |current x t p| ≤ (2*L*C)*n := by
  rw [coefficient ha,abs_mul,abs_of_pos ha]
  have hv : |time x t*along x L p| ≤ C*n := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (along_lt ..).le).trans ht
  rw [show (2*L*C)*n = L*(C*n+C*n) by ring]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hp hv)) ha.le

structure Ranges (x : State B) (L C : ℝ) (A n : ℕ) : Prop where
  origin : ∀ p : people x L, |high x L p| ≤ C*n → p.val ∈ Tail.axis (A*n)
  times : ∀ t : ℤ, |time x t| ≤ C*n → t ∈ Tail.axis (A*n)
  shifted : ∀ t : ℤ, |time x t| ≤ C*n → ∀ p : people x L, |high x L p| ≤ C*n →
    (system B).rank x t p ∈ Tail.axis (A*n)

theorem bounds (hx : Anchored x) (ha : 0 < L) (C : ℝ) :
    ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, Ranges x L C A n := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max (max (L*C) (2*L*C)) (max (C+1) 0)+1)
  have hs := max_lt_iff.mp (lt_sub_iff_add_lt.mpr hA)
  obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp hs.1
  obtain ⟨ha₃,ha₄⟩ := max_lt_iff.mp hs.2
  have h' : 0 < (A:ℝ) := by linarith only [ha₄]
  refine ⟨A,by exact_mod_cast h',?_⟩
  filter_upwards [hx.position_growth.uniform (L*C) one_pos,time_range hx.toNormal C,
    hx.uniform (A:ℝ) one_pos] with n hu ht hr
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have htime (t : ℤ) (hh : |time x t| ≤ C*n) : |(t:ℝ)| ≤ (A:ℝ)*n :=
    (ht t hh).trans (mul_le_mul_of_nonneg_right (by linarith only [ha₃]) h₀)
  constructor
  · intro p hp
    have h : |position x p| ≤ L*C*n := by
      rw [height_aux ha,mul_assoc]
      exact mul_le_mul_of_nonneg_left hp ha.le
    rw [axis_le_real,Nat.cast_mul]
    linarith only [compare (hu p (.inr h)) h,mul_le_mul_of_nonneg_right ha₁.le h₀]
  · intro t hh
    rw [axis_le_real,Nat.cast_mul]
    exact htime t hh
  intro t hh p hp
  have hc := carried ha hp hh
  have hh' : |current x t p| ≤ (A:ℝ)*n :=
    hc.trans (mul_le_mul_of_nonneg_right (by linarith only [ha₂]) h₀)
  have hs := hr t (htime t hh) p (.inr hh')
  rw [abs_sub_comm] at hs
  rw [axis_le_real,Nat.cast_mul]
  linarith only [compare hs hc,mul_le_mul_of_nonneg_right ha₂.le h₀]

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
