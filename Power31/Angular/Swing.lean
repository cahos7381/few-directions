/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.ShiftCalibration

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- A second centered difference at radius d. -/
def swing (F : ℝ → ℝ) (s d : ℝ) := F (s-d) - 2*F s + F (s+d)

def inBand (s ρ : ℝ) := 1/4 ≤ s-ρ ∧ s+ρ ≤ 3/4

def pulse (ρ s d x : ℝ) := swing (fun w => ramp (w-ρ) (w+ρ) x) s d

variable {s d x h u v D ρ : ℝ} {G : ℝ → ℝ}

theorem swing_bound (F G : ℝ → ℝ) (s d h c D : ℝ)
    (ht : ∀ x ∈ ({s-d,s,s+d} : Finset ℝ), |F x - c*(G (x+h) - (x+h))| ≤ D) :
    |swing F s d - c*swing G (s+h) d| ≤ 4*D := by
  have h₀ := abs_le.mp (ht (s-d) (by simp))
  have h₁ := abs_le.mp (ht s (by simp))
  have h₂ := abs_le.mp (ht (s+d) (by simp))
  rw [show s-d+h=s+h-d by ring] at h₀
  rw [show s+d+h=s+h+d by ring] at h₂
  unfold swing
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂]

theorem swing_sum {α : Type*} (S : Finset α) (F : α → ℝ → ℝ) (s d : ℝ) :
    swing (fun t => ∑ i ∈ S, F i t) s d = ∑ i ∈ S, swing (F i) s d := by
  simp only [swing,mul_sum,sum_add_distrib,sum_sub_distrib]

theorem swing_sub (F G : ℝ → ℝ) (s d : ℝ) :
    swing (fun t => F t - G t) s d = swing F s d - swing G s d := by
  unfold swing
  ring

theorem swing_pull (T : Table) (i j : ℕ) (v s d : ℝ) :
    swing (T.pull i j v) s d = 0 := by
  unfold swing Table.pull
  ring

theorem pulse_support (hρ : 0 < ρ) (hb : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), inBand t ρ)
    (hx : pulse ρ s d x ≠ 0) : 1/4 ≤ x ∧ x ≤ 3/4 := by
  have ha : ∀ t : ℝ, t-ρ < t+ρ := fun _ => by linarith
  by_contra! hf
  rcases lt_or_ge x (1/4) with h|h
  · have he : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), ramp (t-ρ) (t+ρ) x = 1 :=
      fun t ht => ramp_left (ha t) (h.le.trans (hb _ ht).1)
    apply hx
    rw [pulse,swing,he _ (by simp),he _ (by simp),he _ (by simp)]
    norm_num
  have hh := hf h
  have he : ∀ t ∈ ({s-d,s,s+d} : Finset ℝ), ramp (t-ρ) (t+ρ) x = 0 :=
    fun t ht => ramp_right (ha t) ((hb _ ht).2.trans hh.le)
  apply hx
  rw [pulse,swing,he _ (by simp),he _ (by simp),he _ (by simp)]
  norm_num

theorem residual_sec (f : ℕ → ℝ) (a n : ℕ) (h : u < v) :
    sec (residual f a n) u v = sec (primitive f a n) u v - (u+v)/2 := by
  unfold residual
  rw [sec_sub,sec_quad _ _ h]
  ring

theorem residual_smooth (f : ℕ → ℝ) (a n : ℕ) (s : ℝ) (hρ : 0 < ρ) :
    sec (residual f a n) (s-ρ) (s+ρ) = smooth f a n ρ s - s := by
  rw [residual_sec _ _ _ (by linarith : s-ρ<s+ρ),smooth]
  ring

end Directions.BandGap.Lift.Polar
