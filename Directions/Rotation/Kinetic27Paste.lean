module

public import Directions.Rotation.Kinetic27Regular

/-!
# Pasting bounded-speed rank curves at prescribed clock times
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {M : Motion} {s t u x y z a b : ℝ} {f g : ℝ → ℝ}

def paste (t : ℝ) (f g : ℝ → ℝ) (u : ℝ) := if u ≤ t then f u else g u

theorem paste_left (f g : ℝ → ℝ) (h : u ≤ t) : paste t f g u = f u := by simp [paste,h]

theorem paste_right (he : f t = g t) (h : t ≤ u) : paste t f g u = g u := by
  rcases h.eq_or_lt with h|h
  · subst u; exact (paste_left _ _ le_rfl).trans he
  simp [paste,h.not_ge]

theorem Timed.paste_at (hf : Timed M a f) (hg : Timed M a g) (he : f t = g t) :
    Timed M a (paste t f g) := by
  intro x y hxy
  rcases le_total y t with hy|hy
  · rw [paste_left _ _ hy,paste_left _ _ (hxy.trans hy)]
    exact hf x y hxy
  rw [paste_right he hy]
  rcases le_total t x with hx|hx
  · rw [paste_right he hx]
    exact hg x y hxy
  rw [paste_left _ _ hx]
  apply (abs_sub_le (g y) (f t) (f x)).trans
  have hu := hg t y hy
  rw [← he] at hu
  linarith only [hu,hf x t hx]

theorem monotone_paste (hf : Monotone f) (hg : Monotone g) (he : f t = g t) :
    Monotone (paste t f g) := by
  intro x y hxy
  rcases le_total y t with hy|hy
  · rw [paste_left _ _ hy,paste_left _ _ (hxy.trans hy)]
    exact hf hxy
  rw [paste_right he hy]
  rcases le_total t x with hx|hx
  · rw [paste_right he hx]
    exact hg hxy
  rw [paste_left _ _ hx]
  exact (hf hx).trans (he.le.trans (hg hy))

theorem RankPath.paste_at (hf : RankPath M a f) (hg : RankPath M a g) (he : f t = g t) :
    RankPath M a (paste t f g) := by
  refine ⟨fun x => ?_,hf.speed.paste_at hg.speed he⟩
  rcases le_total x t with h|h
  · rw [paste_left _ _ h]; exact hf.range _
  rw [paste_right he h]; exact hg.range _

theorem timed_const (M : Motion) (ha : 0 ≤ a) (x : ℝ) : Timed M a (fun _ => x) := by
  intro s t hst
  rw [sub_self,abs_zero]
  exact mul_nonneg ha (sub_nonneg.mpr (M.mono hst))

theorem timed_min (hf : Timed M a f) (hg : Timed M a g) :
    Timed M a (fun t => min (f t) (g t)) := by
  intro s t hst
  have h₁ := abs_le.mp (hf s t hst)
  have h₂ := abs_le.mp (hg s t hst)
  dsimp
  rw [abs_le]
  constructor
  · rcases le_total (f t) (g t) with h|h
    · rw [min_eq_left h]
      linarith only [h₁.1,min_le_left (f s) (g s)]
    rw [min_eq_right h]
    linarith only [h₂.1,min_le_right (f s) (g s)]
  rcases le_total (f s) (g s) with h|h
  · rw [min_eq_left h]
    linarith only [h₁.2,min_le_left (f t) (g t)]
  rw [min_eq_right h]
  linarith only [h₂.2,min_le_right (f t) (g t)]

theorem Timed.negative (hf : Timed M a f) : Timed M a (fun t => -f t) := by
  intro s t hst
  rw [neg_sub_neg,abs_sub_comm]
  exact hf s t hst

theorem timed_max (hf : Timed M a f) (hg : Timed M a g) :
    Timed M a (fun t => max (f t) (g t)) := by
  have he (x y : ℝ) : -min (-x) (-y) = max x y := by
    rcases le_total x y with h|h
    · rw [min_eq_right (neg_le_neg h),neg_neg,max_eq_right h]
    rw [min_eq_left (neg_le_neg h),neg_neg,max_eq_left h]
  simpa only [he] using (timed_min hf.negative hg.negative).negative

def span (M : Motion) (s t : ℝ) := max 0 (M.clock t - M.clock s)

def bridge (M : Motion) (a s x y t : ℝ) :=
  max (x-a*span M s t) (min (x+a*span M s t) y)

theorem bridge_from (M : Motion) (a s x y : ℝ) : bridge M a s x y s = x := by
  simp only [bridge,span,sub_self,max_self,mul_zero,sub_zero,add_zero]
  exact max_eq_left (min_le_left _ _)

theorem bridge_to (hst : s ≤ t) (h : |y-x| ≤ a*(M.clock t-M.clock s)) :
    bridge M a s x y t = y := by
  rw [bridge,span,max_eq_right (sub_nonneg.mpr (M.mono hst))]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [min_eq_right (by linarith),max_eq_right (by linarith)]

theorem bridge_path (M : Motion) (s : ℝ) (ha : 0 ≤ a)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    RankPath M a (bridge M a s x y) := by
  have hm (t : ℝ) : 0 ≤ a * span M s t := mul_nonneg ha (le_max_left _ _)
  have ht : Timed M 1 (span M s) := by
    apply timed_max (timed_const _ zero_le_one _)
    intro u v h
    rw [sub_sub_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr (M.mono h)),one_mul]
  have hu : Timed M a (fun t => a*span M s t) := by
    intro u v h
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using ht u v h) ha
  refine ⟨fun t => ?_,timed_max ?_ (timed_min ?_ (timed_const _ ha _))⟩
  · unfold bridge
    exact ⟨le_max_of_le_right (le_min (add_nonneg hx.1 (hm t)) hy.1),
      max_le (by linarith only [hx.2,hm t]) (min_le_of_right_le hy.2)⟩
  · intro u v h
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hu u v h
  intro u v h
  rw [add_sub_add_left_eq_sub]
  exact hu u v h

end Directions.Kinetic
