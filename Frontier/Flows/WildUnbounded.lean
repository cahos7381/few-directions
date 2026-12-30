/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildRise

/-!
# Every calibrated trajectory clock is unbounded in both time directions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v x u τ : ℤ → ℝ} {p q r : ℤ} {c R : ℝ}

theorem Matches.upper (hm : Matches d v x u τ) (hx : OppositeOrder v x)
    (hR : ∀ j, τ j ≤ R) (a b : ℤ) (hv : v b < v a) :
    u b-u a ≤ R*(x b-x a) := by
  rw [hm hv.ne,mul_comm R]
  exact mul_le_mul_of_nonneg_left (hR _) (sub_nonneg.mpr (hx hv).le)

theorem Matches.lower (hm : Matches d v x u τ) (hx : OppositeOrder v x)
    (hR : ∀ j, -R ≤ τ j) (a b : ℤ) (hv : v a < v b) :
    u b-u a ≤ R*(x a-x b) := by
  have he := mul_le_mul_of_nonneg_left (hR (d.hit a b)) (sub_nonneg.mpr (hx hv).le)
  linarith only [he,hm hv.ne]

theorem Matches.unbounded_watch (hm : Matches d v x u τ) (hx : OppositeOrder v x)
    (hu : Monotone u) (hl : Levels d x u τ) (hw : Windows d v v)
    (hp : v p < v q) (hr : v q < v r) (ht : Monotone τ) (hj : ∃ j, 0 < τ j) :
    Escapes τ := by
  obtain ⟨c,hc,hg⟩ := hl.repeated hw hp hr ht hj
  constructor
  · apply ht.tendsto_atTop_atTop
    intro b
    by_contra! hb
    let R := |b|+1
    have hR : 0 < R := by unfold R; positivity
    have h₁ := hm.upper hx (R := R) fun j => by unfold R; linarith [hb j,le_abs_self b]
    have he := hg.rise hc hx hu hR (.inl (h₁ q))
    obtain ⟨m,hm⟩ := (he.eventually (eventually_gt_atTop (u r+R*(x p-x r)))).exists
    obtain ⟨k,hk,ha,hb⟩ := hw.middle hp hr m
    linarith only [hm,h₁ r k hb,hu hk.le,mul_lt_mul_of_pos_left (hx ha) hR]
  apply ht.tendsto_atBot_atBot
  intro b
  by_contra! hb
  let R := |b|+1
  have hR : 0 < R := by unfold R; positivity
  have h₁ := hm.lower hx (R := R) fun j => by unfold R; linarith [hb j,neg_le_abs b]
  have he := hg.rise hc hx hu hR (.inr (h₁ q))
  obtain ⟨m,hm⟩ := (he.eventually (eventually_gt_atTop (u p+R*(x p-x r)))).exists
  obtain ⟨k,hk,ha,hb⟩ := hw.middle hp hr m
  linarith only [hm,h₁ p k ha,hu hk.le,mul_lt_mul_of_pos_left (hx hb) hR]

end Directions.BandGap.Lift.Rank.Wild
