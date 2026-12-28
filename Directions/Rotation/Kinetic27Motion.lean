module

public import Directions.Rotation.Kinetic27Rank

/-!
# Metric families parametrized by a clock and a rank
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


/-- Distances between two states of the sweep. Both ranks are in [0,1].
The clock is allowed to be constant on nontrivial intervals. -/
structure Motion where
  clock : ℝ → ℝ
  cont : Continuous clock
  mono : Monotone clock
  gap : ℝ → ℝ → ℝ → ℝ → ℝ
  symm : ∀ s x t y, gap s x t y = gap t y s x
  triangle : ∀ s x t y u z, gap s x u z ≤ gap s x t y + gap t y u z
  upper : ∀ s x t y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 →
    gap s x t y ≤ |y-x| + 2*|clock t-clock s|

variable {M : Motion} {s t u x y z a b : ℝ} {f g : ℝ → ℝ}

def Motion.reverse (M : Motion) : Motion where
  clock s := -M.clock (-s)
  cont := M.cont.comp continuous_neg |>.neg
  mono := fun _ _ h => neg_le_neg (M.mono (neg_le_neg h))
  gap s x t y := M.gap (-s) x (-t) y
  symm _ _ _ _ := M.symm _ _ _ _
  triangle _ _ _ _ _ _ := M.triangle _ _ _ _ _ _
  upper s x t y hx hy := by
    rw [neg_sub_neg,abs_sub_comm (M.clock _)]
    exact M.upper _ _ _ _ hx hy

def Timed (M : Motion) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ t → |f t - f s| ≤ a*(M.clock t-M.clock s)

theorem Timed.abs (h : Timed M a f) (t s : ℝ) :
    |f t-f s| ≤ a*|M.clock t-M.clock s| := by
  rcases le_total s t with ht|ht
  · rw [abs_of_nonneg (sub_nonneg.mpr (M.mono ht))]
    exact h s t ht
  rw [abs_sub_comm,abs_sub_comm (M.clock _),abs_of_nonneg (sub_nonneg.mpr (M.mono ht))]
  exact h t s ht

theorem Timed.reverse (h : Timed M.reverse a f) : Timed M a (fun x => f (-x)) := by
  intro s t hst
  have hu := h _ _ (neg_le_neg hst)
  simp only [Motion.reverse,neg_neg,neg_sub_neg] at hu
  rw [abs_sub_comm]
  exact hu

theorem Timed.continuous (h : Timed M a f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht := (((M.cont.tendsto x).sub_const (M.clock x)).abs.const_mul a)
  simp only [sub_self,abs_zero,mul_zero] at ht
  rw [Metric.continuousAt_iff']
  intro ε he
  filter_upwards [ht.eventually (eventually_lt_nhds he)] with y hy
  rw [Real.dist_eq]
  exact (h.abs _ _).trans_lt hy

structure RankPath (M : Motion) (a : ℝ) (f : ℝ → ℝ) : Prop where
  range : ∀ t, f t ∈ Icc (0:ℝ) 1
  speed : Timed M a f

theorem RankPath.reverse (h : RankPath M.reverse a f) : RankPath M a (fun x => f (-x)) :=
  ⟨fun _ => h.range _,h.speed.reverse⟩

theorem RankPath.gap (h : RankPath M a f) (hst : s ≤ t) :
    M.gap s (f s) t (f t) ≤ (a+2)*(M.clock t-M.clock s) := by
  have hu := M.upper s _ t _ (h.range s) (h.range t)
  rw [abs_of_nonneg (sub_nonneg.mpr (M.mono hst))] at hu
  linarith only [hu,h.speed _ _ hst]

theorem Motion.same (M : Motion) (s : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : M.gap s x s y ≤ |y-x| := by
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using M.upper s x s y hx hy

theorem Motion.point (M : Motion) (s : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : M.gap s x s x ≤ 0 := by
  simpa only [sub_self,abs_zero] using M.same s hx hx

theorem Motion.compare (M : Motion) (s t : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (z u : ℝ) :
    M.gap s x t u ≤ |y-x| + 2*|M.clock z-M.clock s| + M.gap z y t u :=
  (M.triangle _ _ _ _ _ _).trans (add_le_add (M.upper _ _ _ _ hx hy) le_rfl)

end Directions.Kinetic
