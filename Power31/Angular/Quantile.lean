/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.MarkedBank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- Relative height on an interval between two ranks. -/
def rel (f : ℕ → ℝ) (a n : ℕ) (x : ℝ) :=
  (x - f a) / (f (a+n) - f a)

/-- Flatness in units of the chord, tested at each rank including the
right endpoint. A constant chord of positive rank length has score one. -/
def flat (f : ℕ → ℝ) (a n : ℕ) : ℝ :=
  (range (n+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    fun j => |rel f a n (f (a+j)) - j / (n:ℝ)|

variable {f : ℕ → ℝ} {a n j i : ℕ} {c : ℝ}

theorem le_flat (f : ℕ → ℝ) (a : ℕ) (h : j ≤ n) :
    |rel f a n (f (a+j)) - j / (n:ℝ)| ≤ flat f a n :=
  le_sup' (fun j => |rel f a n (f (a+j)) - j / (n:ℝ)|) (mem_range.mpr (Nat.lt_succ_of_le h))

theorem flat_le (h : ∀ j ≤ n, |rel f a n (f (a+j)) - j/(n:ℝ)| ≤ c) :
    flat f a n ≤ c := by
  apply sup'_le
  intro j hj
  exact h j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem flat_nonneg (f : ℕ → ℝ) (a n : ℕ) : 0 ≤ flat f a n :=
  (abs_nonneg _).trans (le_flat f a (Nat.zero_le n))

theorem rel_bound (hf : Monotone f) (h₁ : a ≤ i) (h₂ : i ≤ a+n) :
    0 ≤ rel f a n (f i) ∧ rel f a n (f i) ≤ 1 := by
  have h := sub_nonneg.mpr (hf (h₁.trans h₂))
  exact ⟨div_nonneg (sub_nonneg.mpr (hf h₁)) h,
    div_le_one_of_le₀ (sub_le_sub (hf h₂) le_rfl) h⟩

theorem flat_one (hf : Monotone f) (a n : ℕ) : flat f a n ≤ 1 := by
  apply flat_le
  intro j hj
  obtain ⟨h₁,h₂⟩ := rel_bound hf (Nat.le_add_right a j) (Nat.add_le_add_left hj a)
  have h : (j:ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have h' : (0:ℝ) ≤ (j:ℝ)/n := by positivity
  rw [abs_le]
  constructor <;> linarith only [h,h',h₁,h₂]

theorem flat_pos_span (hf : Monotone f) (hn : 0 < n) (h : flat f a n < 1) :
    f a < f (a+n) := by
  refine (hf (Nat.le_add_right a n)).lt_of_ne ?_
  intro he
  have hh := (le_flat f a (le_refl n)).trans_lt h
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp [rel,←he,div_self hp.ne'] at hh

end Directions.BandGap.Lift.Polar
