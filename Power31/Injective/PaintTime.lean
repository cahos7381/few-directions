/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintVisual

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

open _root_.Lift30
namespace Bands
namespace Kit
variable {L : ℝ} {D : Kit x L}
attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

namespace Run
variable (R : Run F y)

theorem window (u : ℕ → ℤ) (h : ∀ m, u m ∈ F.span (R.s m)) (i : ℤ) :
    ∀ᶠ m in atTop, |((u m+i:ℤ):ℝ)| ≤ 6*F.size (R.s m) := by
  filter_upwards [(F.size_grows.comp R.grows).eventually
    (eventually_ge_atTop |(i:ℝ)|)] with m hm
  rw [comp_apply] at hm
  rw [Int.cast_add]
  exact (abs_add_le _ _).trans (by linarith only [in_span.mp (h m),hm])

theorem discrepancy (j : ℤ) :
    Tendsto (fun m => F.stamp (R.s m) (R.t m+j) -
      ((R.t m+j:ℤ):ℝ)/F.size (R.s m)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [R.window R.t R.times j,(F.grows.comp R.grows).eventually
    (D.drawn.time_growth.uniform 6 (show 0 < ε/2 by positivity))] with m hm hu
  rw [Real.dist_eq,sub_zero,stamp,←sub_div,abs_div,abs_of_pos (F.size_pos _),
    div_lt_iff₀ (F.size_pos _)]
  exact (hu _ (.inl hm)).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self he) (F.size_pos _))

theorem delay (j : ℤ) :
    Tendsto (fun m => F.stamp (R.s m) (R.t m+j) - F.stamp (R.s m) (R.t m))
      atTop (𝓝 0) := by
  have ht := ((R.discrepancy j).sub (R.discrepancy 0)).add
    ((F.size_grows.comp R.grows).const_div_atTop (j:ℝ))
  rw [sub_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with m
  simp only [comp_apply,add_zero,Int.cast_add]
  ring

theorem carried (j i : ℤ) :
    Tendsto (fun m => F.levelAt (R.s m) (R.t m+j) (R.index m i)) atTop
      (𝓝 (Walking.height y i)) := by
  have ht := (R.height_lim i).sub ((R.delay j).mul (R.amp_lim i))
  rw [zero_mul,sub_zero] at ht
  apply ht.congr'
  filter_upwards with m
  unfold zval levelAt
  ring

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
