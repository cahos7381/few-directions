/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankRatios

/-!
# Compact observations of two gaps detect every relative scale
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

abbrev Ratios := ℤ → ℤ → ℝ

def edge (t : Clock) (n : ℕ) (e : ℤ) := t n (e+1)-t n e

def fraction (t : Clock) (e h : ℤ) (n : ℕ) :=
  edge t n e / (edge t n e + edge t n h)

structure Observes (θ : Ratios) (t : Clock) : Prop where
  strict : ∀ {x y : ℤ}, x < y → ∀ᶠ n in atTop, t n x < t n y
  read : ∀ e h, Tendsto (fraction t e h) atTop (𝓝 (θ e h))

def ratio (θ : Ratios) (e h : ℤ) := θ e h / (1-θ e h)

def Peak (θ : Ratios) (h : ℤ) := ∀ e, θ e h < 1

namespace Observes

variable {t : Clock} {θ : Ratios} {e h : ℤ}

theorem pos (hr : Observes θ t) (e : ℤ) :
    ∀ᶠ n in atTop, 0 < edge t n e :=
  (hr.strict (show e < e+1 by omega)).mono fun _ h => sub_pos.mpr h

theorem finite (hr : Observes θ t) (he : θ e h < 1) :
    Tendsto (lag t h e (e+1)) atTop (𝓝 (ratio θ e h)) := by
  have ht := hr.read e h
  apply (ht.div (ht.const_sub 1) (sub_pos.mpr he).ne').congr'
  filter_upwards [hr.pos e,hr.pos h] with n hn hn'
  change fraction t e h n / (1-fraction t e h n) = edge t n e / edge t n h
  unfold fraction
  have hne := (add_pos hn hn').ne'
  rw [one_sub_div hne,add_sub_cancel_left]
  exact div_div_div_cancel_right₀ hne _ _

theorem escape (hr : Observes θ t) (he : ¬ θ e h < 1) :
    Tendsto (lag t h e (e+1)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  let M := max c 0
  have hm : 0 < M+1 := add_pos_of_nonneg_of_pos (le_max_right ..) zero_lt_one
  have hc : M/(M+1) < θ e h := lt_of_lt_of_le
    ((div_lt_iff₀ hm).mpr (by linarith)) (le_of_not_gt he)
  filter_upwards [(hr.read e h).eventually (eventually_gt_nhds hc),hr.pos e,hr.pos h]
    with n hn ha hb
  change c ≤ edge t n e / edge t n h
  apply (le_max_left c 0).trans
  apply (le_div_iff₀ hb).mpr
  have hh := (div_lt_div_iff₀ hm (add_pos ha hb)).mp hn
  linarith only [hh]

theorem limits (hr : Observes θ t) : GapLimits t where
  strict := hr.strict
  dichotomy e h := by
    by_cases h' : θ e h < 1
    · exact Or.inl ⟨_,hr.finite h'⟩
    exact Or.inr (hr.escape h')

theorem finite_iff (hr : Observes θ t) : FiniteLag t h e (e+1) ↔ θ e h < 1 := by
  refine ⟨?_,fun he => ⟨_,hr.finite he⟩⟩
  rintro ⟨c,hc⟩
  by_contra hn
  exact not_tendsto_atTop_of_tendsto_nhds hc (hr.escape hn)

def scale (hr : Observes θ t) : Scale where
  le e h := θ e h < 1
  total x y := (hr.limits.total x y).imp hr.finite_iff.mp hr.finite_iff.mp
  trans he hh := hr.finite_iff.mp (hr.limits.trans (hr.finite_iff.mpr he) (hr.finite_iff.mpr hh))

theorem reads (hr : Observes θ t) : Reads hr.scale t where
  strict := hr.strict
  finite h := hr.finite_iff.mpr h
  escape h := hr.escape h

end Observes

end Directions.BandGap.Lift.Rank
