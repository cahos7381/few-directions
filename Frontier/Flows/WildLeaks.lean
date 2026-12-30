/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildTriangle

/-!
# An escaping side of a triangle has negligible horizontal length
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v : ℤ → ℝ} {s : Scale} {t X U : Clock} {h x y z : ℤ}

theorem far_lag (hr : Reads s t) (hp : ¬ s.Pass h x y) (K : ℝ) :
    ∀ᶠ n in atTop, K < lag t h x y n := by
  unfold Scale.Pass at hp
  push Not at hp
  obtain ⟨e,hl,hu,he⟩ := hp
  filter_upwards [(hr.escape he).eventually (eventually_gt_atTop K),
    hr.weak hl,hr.weak (show e+1 ≤ y by omega),hr.strict (show h < h+1 by omega)] with n hn ha hb hd
  exact hn.trans_le (div_le_div_of_nonneg_right (sub_le_sub hb ha) (sub_nonneg.mpr hd.le))

theorem escaping_lag (hr : Reads s t) (hp : ¬ s.Linked h x y) (K : ℝ) :
    ∀ᶠ n in atTop, K < |lag t h x y n| := by
  rcases not_and_or.mp hp with h|h
  · exact (far_lag hr h K).mono fun _ he => he.trans_le (le_abs_self _)
  filter_upwards [far_lag hr h K] with n hn
  unfold lag at *
  rw [← neg_sub,neg_div,abs_neg]
  exact hn.trans_le (le_abs_self _)

theorem Realizes.lean (he : Realizes d v t X U) (hr : Reads s t)
    (hxy : v x ≠ v y) (hyz : v y ≠ v z) (hxz : v x ≠ v z)
    (hn : ∀ᶠ n in atTop, X n y ≠ X n z)
    (ha : s.Linked h (d.hit x y) (d.hit y z))
    (hb : ¬ s.Linked h (d.hit x y) (d.hit x z)) :
    ∀ᶠ n in atTop, 4*|X n x-X n z| < |X n y-X n z| := by
  obtain ⟨c,hc⟩ := hr.finite_of_linked ha
  filter_upwards [he.triangle hxy hyz hxz,
    escaping_lag hr hb (4*(|c|+1)),hc.abs.eventually (eventually_lt_nhds
      (show |c| < |c|+1 by linarith)),hn] with n ht hs hl hz
  have hh : (X n x-X n z)*lag t h (d.hit x y) (d.hit x z) n =
      (X n y-X n z)*lag t h (d.hit x y) (d.hit y z) n := by
    unfold lag
    rw [← mul_div_assoc,← mul_div_assoc,ht]
  have hm := congrArg abs hh
  simp only [abs_mul] at hm
  have hp : 0 < |X n y-X n z| := abs_pos.mpr (sub_ne_zero.mpr hz)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ |c|+1 by positivity)
  linarith only [hm,mul_le_mul_of_nonneg_left hs.le (abs_nonneg (X n x-X n z)),
    mul_lt_mul_of_pos_left hl hp]

end Directions.BandGap.Lift.Rank.Wild
