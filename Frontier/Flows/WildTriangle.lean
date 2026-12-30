/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildMaximum
public import Lift30.Ranks.RankRead
public import Mathlib.Tactic.LinearCombination

/-!
# Finite triangles between particles of unequal velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
def Realizes (d : Matrix) (a : ℤ → ℝ) (t X U : Clock) : Prop :=
  ∀ x y, a x ≠ a y → ∀ᶠ n in atTop,
    U n x - U n y = (X n x - X n y)*t n (d.hit x y)

variable {d : Matrix} {s : Scale} {t X U : Clock} {x y z : ℤ} {a v : ℤ → ℝ}

theorem Realizes.triangle (h : Realizes d a t X U) (hxy : a x ≠ a y) (hyz : a y ≠ a z) (hxz : a x ≠ a z) :
    ∀ᶠ n in atTop, (X n x-X n z)*(t n (d.hit x z)-t n (d.hit x y)) =
      (X n y-X n z)*(t n (d.hit y z)-t n (d.hit x y)) := by
  filter_upwards [h _ _ hxy,h _ _ hyz,h _ _ hxz] with n ha hb hc
  linear_combination ha + hb - hc

theorem Realizes.triangles (h : Realizes d a t X U) (hr : Reads s t)
    (hv : ∀ x, Tendsto (fun n => X n x) atTop (𝓝 (v x))) (hi : ∀ ⦃i k⦄, a i ≠ a k → v i ≠ v k) :
    TransitiveHits d a s := by
  intro x y z hxy hyz hxz e he
  obtain ⟨c,hc⟩ := hr.finite_of_linked he
  have ht := (hv x).sub (hv z)
  have hn := sub_ne_zero.mpr (hi hxz)
  have hq := ((hv y).sub (hv z)).div ht hn
  apply hr.linked_iff.mpr
  refine ⟨_,(hq.mul hc).congr' ?_⟩
  filter_upwards [ht.eventually_ne hn,h.triangle hxy hyz hxz] with n hd he
  change X n x - X n z ≠ 0 at hd
  change (X n y - X n z) / (X n x - X n z) * lag t e (d.hit x y) (d.hit y z) n =
    lag t e (d.hit x y) (d.hit x z) n
  unfold lag
  rw [← mul_div_assoc,div_mul_eq_mul_div,← he,mul_div_cancel_left₀ _ hd]

end Directions.BandGap.Lift.Rank.Wild
