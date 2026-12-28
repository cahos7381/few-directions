module

public import Directions.Rotation.Volterra27Comparison

/-!
# Tail masses and backward moments of a monotone profile
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- A profile on the interval of tail lengths used below. -/
structure Window (q : ℝ → ℝ) : Prop where
  mono : Monotone q
  floor : 1 / 5 ≤ q (12/25)
  cap : q 1 ≤ 1

/-- Cumulative integral read from the right endpoint. -/
def total (q : ℝ → ℝ) (m : ℝ) := ∫ u in (1-m)..1, q u

/-- First moment with distance measured from the right endpoint. -/
def moment (q : ℝ → ℝ) (m : ℝ) := ∫ u in (1-m)..1, (1-u)*q u

variable {q : ℝ → ℝ} {m s a b : ℝ}

theorem total_zero (q : ℝ → ℝ) : total q 0 = 0 := by simp [total]

theorem moment_zero (q : ℝ → ℝ) : moment q 0 = 0 := by simp [moment]

theorem total_sub (hq : Monotone q) (m s : ℝ) :
    total q m - total q s = ∫ u in (1-m)..(1-s), q u := by
  unfold total
  exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
    hq.intervalIntegrable hq.intervalIntegrable).symm

theorem moment_integrable (hq : Monotone q) (a b : ℝ) :
    IntervalIntegrable (fun u => (1-u)*q u) volume a b :=
  hq.intervalIntegrable.continuousOn_mul (by fun_prop)

theorem moment_sub (hq : Monotone q) (m s : ℝ) :
    moment q m - moment q s = ∫ u in (1-m)..(1-s), (1-u)*q u := by
  unfold moment
  exact sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals
    (moment_integrable hq _ _) (moment_integrable hq _ _)).symm

theorem total_continuous (hq : Monotone q) : Continuous (total q) := by
  have h := intervalIntegral.continuous_primitive
    (fun a b : ℝ => (hq.intervalIntegrable : IntervalIntegrable q volume a b)) 1
  have hh := h.neg.comp (show Continuous (fun m : ℝ => 1-m) by fun_prop)
  exact hh.congr fun m => (intervalIntegral.integral_symm _ _).symm

theorem Window.bounds (w : Window q) (hm : m ≤ 13/25) :
    1/5 ≤ q (1-m) :=
  w.floor.trans (w.mono (by linarith))

theorem Window.positive (w : Window q) (hm : m ≤ 13/25) : 0 < q (1-m) :=
  lt_of_lt_of_le (by norm_num) (w.bounds hm)

theorem total_bounds (hq : Monotone q) (hs : s ≤ m) :
    (m-s)*q (1-m) ≤ total q m - total q s ∧
    total q m - total q s ≤ (m-s)*q (1-s) := by
  have h : 1-m ≤ 1-s := sub_le_sub_left hs _
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) h
    (intervalIntegrable_const (c := q (1-m))) hq.intervalIntegrable (fun _ hu => hq hu.1)
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) h hq.intervalIntegrable
    (intervalIntegrable_const (c := q (1-s))) (fun _ hu => hq hu.2)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show 1-s-(1-m) = m-s by ring] at h₁ h₂
  rw [total_sub hq]
  exact ⟨h₁,h₂⟩

theorem Window.increment (w : Window q) (hm : m ≤ 13/25) (hs : s ≤ m) :
    m-s ≤ 5 * (total q m - total q s) := by
  linarith only [(total_bounds w.mono hs).1,
    mul_le_mul_of_nonneg_left (w.bounds hm) (sub_nonneg.mpr hs)]

theorem Window.growth (w : Window q) (hm : m ∈ Icc (0:ℝ) (13/25)) :
    m/5 ≤ total q m ∧ total q m ≤ m := by
  have h := w.increment hm.2 hm.1
  have h' := (total_bounds w.mono hm.1).2
  rw [total_zero, sub_zero] at h h'
  rw [sub_zero] at h h'
  rw [sub_zero] at h'
  exact ⟨by linarith, (h'.trans (mul_le_of_le_one_right hm.1 w.cap))⟩

theorem Window.strict (w : Window q) :
    StrictMonoOn (total q) (Icc (0:ℝ) (13/25)) := by
  intro s _ m hm hsm
  linarith only [w.increment hm.2 hsm.le, hsm]

theorem Window.moment_bounds (w : Window q) (hm : m ≤ 13/25) (hs : s ≤ m) :
    s * (total q m - total q s) ≤ moment q m - moment q s ∧
    moment q m - moment q s ≤ m * (total q m - total q s) := by
  have h : 1-m ≤ 1-s := sub_le_sub_left hs _
  have hq (u : ℝ) (hu : u ∈ Icc (1-m) (1-s)) : 0 ≤ q u :=
    (w.positive hm).le.trans (w.mono hu.1)
  rw [total_sub w.mono, moment_sub w.mono,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on h (w.mono.intervalIntegrable.const_mul _)
      (moment_integrable w.mono _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.2]) (hq u hu)
  · apply intervalIntegral.integral_mono_on h (moment_integrable w.mono _ _)
      (w.mono.intervalIntegrable.const_mul _)
    intro u hu
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.1]) (hq u hu)

theorem Window.moment_pos (w : Window q) (hm : m ∈ Icc (0:ℝ) (13/25)) :
    0 ≤ moment q m := by
  have h := (w.moment_bounds hm.2 hm.1).1
  rwa [zero_mul, moment_zero, sub_zero] at h

end Directions.Volterra
