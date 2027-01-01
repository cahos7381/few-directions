/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.CdfCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {a b m n i : ℕ} {f : ℕ → ℝ} {x y u v ρ : ℝ}

theorem cdf_pair (hf : Monotone f) (h : Inside a n b m) (hx : f b < x) (hx' : x < f (b+m)) :
    |mass a n (fun i => f i ≤ x) - guide f a n b m x| ≤ allowance f n b m ∧
    |mass a n (fun i => f i < x) - guide f a n b m x| ≤ allowance f n b m :=
  ⟨cdf_near hf h (fun _ _ he hp => (hf he).trans hp) hx.le hx'.not_ge
    (fun _ hp => hp) (fun _ hp => le_of_not_ge hp),
   cdf_near hf h (fun _ _ he hp => (hf he).trans_lt hp) hx hx'.not_gt
    (fun _ hp => hp.le) (fun _ hp => le_of_not_gt hp)⟩

theorem affine_control (hf : Monotone f) (h : Inside a n b m)
    (hg : ∀ t, guide f a n b m t = u+v*t) :
    Controlled (fun t => f b < t ∧ t < f (b+m))
      (fun t => primitive f a n t - quad u v t) (allowance f n b m) := by
  apply Controlled.of_sec ((bar a n).image f)
  · intro x y z hx hy hxz hzy
    exact ⟨hx.1.trans_le hxz,hzy.trans_lt hy.2⟩
  intro x y hx hy hxy hs
  have ho : ∀ i ∈ bar a n, ramp x y (f i) = bit (fun i => f i ≤ x) i := by
    intro i hi
    have h := (ramp_step hxy (hs _ (mem_image_of_mem f hi))).1
    by_cases ht : f i ≤ x <;> simpa [bit,ht] using h
  have ho' : ∀ i ∈ bar a n, ramp x y (f i) = bit (fun i => f i < y) i := by
    intro i hi
    have h := (ramp_step hxy (hs _ (mem_image_of_mem f hi))).2
    by_cases ht : f i < y <;> simpa [bit,ht] using h
  have hl := (cdf_pair hf h hx.1 hx.2).1
  have hr := (cdf_pair hf h hy.1 hy.2).2
  rw [←mean_bit,←mean_congr ho,hg] at hl
  rw [←mean_bit,←mean_congr ho',hg] at hr
  rw [sec_sub,sec_quad _ _ hxy,sec_mean,abs_le]
  constructor <;> linarith only [abs_le.mp hl,abs_le.mp hr]

/-- Average the CDF over a symmetric physical interval by two evaluations
of its primitive. No continuous-law convention at ties is required. -/
def smooth (f : ℕ → ℝ) (a n : ℕ) (ρ s : ℝ) := sec (primitive f a n) (s-ρ) (s+ρ)

theorem smooth_range (f : ℕ → ℝ) (a n : ℕ) (hρ : 0 < ρ) (s : ℝ) :
    0 ≤ smooth f a n ρ s ∧ smooth f a n ρ s ≤ 1 :=
  sec_mean_range f a n (by linarith)

theorem smooth_guide (hf : Monotone f) (h : Inside a n b m) (hρ : 0 < ρ)
    (hl : f b < x-ρ) (hr : x+ρ < f (b+m)) :
    |smooth f a n ρ x - guide f a n b m x| ≤ allowance f n b m := by
  let u := guide f a n b m 0
  let v := (m/(n:ℝ))/(f (b+m)-f b)
  have hg : ∀ t, guide f a n b m t = u+v*t := by
    intro t
    unfold u v guide rel
    ring
  have hu := affine_control hf h hg
  have hh : x-ρ < x+ρ := by linarith
  have hv := hu.bound ⟨hl,hh.trans hr⟩ ⟨hl.trans hh,hr⟩ hh
  rw [sec_sub,sec_quad _ _ hh,show (x-ρ+(x+ρ))/2=x by ring,←hg] at hv
  exact hv

theorem smooth_rank (hf : Monotone f) (h : Inside a n b m) (hρ : 0 < ρ)
    (hb : b ≤ i) (hi : i ≤ b+m) (hl : f b < f i - ρ) (hr : f i + ρ < f (b+m)) :
    |smooth f a n ρ (f i) - ((i:ℝ)-a)/n| ≤ 2*(m/(n:ℝ))*flat f b m + 1/n := by
  have hm : 0 < m := by
    by_contra! hu
    rw [show i=b by omega] at hl
    linarith
  have hh := smooth_guide hf h hρ hl hr
  unfold allowance at hh
  refine (abs_sub_le _ (guide f a n b m (f i)) _).trans ?_
  linarith only [hh,guide_rank f a n hb hi hm]

def residual (f : ℕ → ℝ) (a n : ℕ) (s : ℝ) := primitive f a n s - quad 0 1 s

theorem residual_bound (hf : Monotone f) (hn : 0 < n) (hl : f a = 0) (hr : f (a+n)=1) :
    Controlled (fun t => 0 < t ∧ t < 1) (residual f a n) (flat f a n + 1/n) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hg : ∀ x, guide f a n a n x = 0+1*x := by
    intro x
    simp [guide,rel,hl,hr,div_self hp.ne']
  have hh := affine_control hf (show Inside a n a n from ⟨le_rfl,le_rfl⟩) hg
  rw [hl,hr,allowance,div_self hp.ne',one_mul] at hh
  exact hh

end Directions.BandGap.Lift.Polar
