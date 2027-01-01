/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintColumns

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

abbrev word (m : ℕ) (i : ℤ) := F.report (R.s m) (R.t m) (R.b m+i)

theorem report_lim (i : ℤ) :
    Tendsto (fun m => R.word m i) atTop (𝓝 (hue y (0,i) 6)) := by
  apply (R.reading 0 i 6).congr'
  filter_upwards with m
  rw [add_zero,paint_report]

theorem report_vanish (hr : hue y 0 3 = 0) (i : ℤ) :
    Tendsto (fun m => R.word m i) atTop (𝓝 0) := by
  have hh := (R.r_lim 0).abs.mul (tendsto_const_nhds (x:=(2:ℝ)))
  rw [show ((0,0):Tail.Window) = 0 from rfl,hr,abs_zero,zero_mul] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ hh
  intro m
  rw [rowR,add_zero]
  exact F.report_bound ..

theorem report_pos (hr : hue y 0 3 ≠ 0) (i : ℤ) :
    Tendsto (fun m => R.word m i) atTop
      (𝓝 (hue y 0 3 * Score.residue (dev (ground y) L i) (Walking.height y i) (rate y 0))) := by
  have hd := R.d_limit i
  have hz := R.height_lim i
  have hc := R.c_lim (j:=0) hr
  have hh := (R.r_lim 0).mul (hd.mul
    ((squash_continuous.tendsto _).comp (hz.sub (hc.mul hd))))
  apply hh.congr'
  filter_upwards with m
  simp only [rowC,rowR,add_zero,comp_apply]
  rfl

include R in
theorem report_eq (i : ℤ) :
    hue y (0,i) 6 =
      hue y 0 3 * Score.residue (dev (ground y) L i) (Walking.height y i) (rate y 0) := by
  apply tendsto_nhds_unique (R.report_lim i)
  by_cases hr : hue y 0 3 = 0
  · rw [hr,zero_mul]
    exact R.report_vanish hr i
  exact R.report_pos hr i

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
