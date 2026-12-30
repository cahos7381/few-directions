/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankTriangle

/-!
# The total preorder of asymptotic gap sizes
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

structure GapLimits (t : Clock) : Prop where
  strict : ∀ {x y : ℤ}, x < y → ∀ᶠ n in atTop, t n x < t n y
  dichotomy : ∀ e h, FiniteLag t h e (e+1) ∨ Tendsto (lag t h e (e+1)) atTop atTop

variable {t : Clock} {e h k : ℤ}

theorem GapLimits.trans (hg : GapLimits t) (he : FiniteLag t h e (e+1))
    (hh : FiniteLag t k h (h+1)) : FiniteLag t k e (e+1) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hh
  refine ⟨a*b,(ha.mul hb).congr' ?_⟩
  filter_upwards [hg.strict (show h < h+1 by omega)] with n hn
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr hn.ne')

theorem GapLimits.total (hg : GapLimits t) (e h : ℤ) :
    FiniteLag t h e (e+1) ∨ FiniteLag t e h (h+1) := by
  rcases hg.dichotomy e h with h₁|h₁
  · exact Or.inl h₁
  right
  refine ⟨0,h₁.inv_tendsto_atTop.congr' ?_⟩
  filter_upwards with n
  simp only [Pi.inv_apply,lag,inv_div]

def GapLimits.scale (hg : GapLimits t) : Scale where
  le e h := FiniteLag t h e (e+1)
  trans := hg.trans
  total := hg.total

theorem GapLimits.reads (hg : GapLimits t) : Reads hg.scale t where
  strict := hg.strict
  finite := id
  escape := fun {e h} he => (hg.dichotomy e h).resolve_left he

theorem GapLimits.bounded_iff (hg : GapLimits t) (e h : ℤ) :
    hg.scale.le e h ↔ ∃ m N : ℕ, ∀ n ≥ N, lag t h e (e+1) n ≤ m := by
  constructor
  · intro he
    obtain ⟨c,hc⟩ := hg.reads.finite he
    obtain ⟨m,hm⟩ := exists_nat_gt c
    exact ⟨m,eventually_atTop.mp ((hc.eventually_lt_const hm).mono fun _ h => h.le)⟩
  rintro ⟨m,N,hN⟩
  by_contra hn
  obtain ⟨n,h₁,h₂⟩ := ((hg.reads.escape hn).eventually (eventually_gt_atTop (m:ℝ)) |>.and
    (eventually_ge_atTop N)).exists
  exact h₁.not_ge (hN n h₂)

theorem GapLimits.observable {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Clock}
    (hg : ∀ ω, GapLimits (c ω))
    (ht : ∀ n j, Measurable (fun ω => c ω n j)) :
    Scale.Observable (fun ω => (hg ω).scale) := by
  intro e h
  simp only [GapLimits.bounded_iff]
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro m
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro N
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply (MeasurableSet.const _).imp
  have hm : Measurable (fun ω => lag (c ω) h e (e+1) n) :=
    ((ht n _).sub (ht n _)).div ((ht n _).sub (ht n _))
  exact hm measurableSet_Iic

end Directions.BandGap.Lift.Rank
