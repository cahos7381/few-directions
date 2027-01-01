/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintRun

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

abbrev dev (x : State B) (L : ℝ) (i : ℤ) := Walking.signal L ((system B).space.move i x)
abbrev countAt (m : ℕ) (i : ℤ) :=
  Walking.signal L ((system B).root x (R.t m) (R.b m+i))
abbrev zval (m : ℕ) (i : ℤ) := F.levelAt (R.s m) (R.t m) (R.index m i)

theorem inside (hi : i ∈ people (ground y) L) : ∀ᶠ m in atTop, R.index m i ∈ people x L := by
  have ht := (R.save 0 i).fst_nhds
  rw [(R.Y.member i).mpr hi,nhds_discrete,tendsto_pure] at ht
  filter_upwards [ht] with m hm
  apply (source_in x L _ _).mp
  apply (notice_in ..).mp
  simpa only [add_zero] using hm

theorem d_limit (i : ℤ) :
    Tendsto (fun m => R.countAt m i) atTop (𝓝 (dev (ground y) L i)) := by
  have ht := (continuous_subtypeVal.tendsto _).comp (R.save 0 i).snd_nhds.snd_nhds
  have he : ((badge y (0,i)).2.2:ℝ) = dev (ground y) L i := by
    rw [R.Y.signal,Flow.root,(system B).time.zero]
  rw [he] at ht
  apply ht.congr'
  filter_upwards with m
  simpa only [countAt,add_zero,comp_apply] using
    notice_signal ((system B).root x (R.t m) (R.b m+i)) L

include R in
theorem d_eq (hi : i ∈ people (ground y) L) :
    dev (ground y) L i = velocity (ground y) i/L - Walking.center L (ground y) := by
  change |velocity (ground y) i| < L at hi
  rw [dev,Walking.signal,wave,Walking.mass,velocity_space,zero_add,ite_eq_left hi,ite_eq_left hi,mul_one]
  have he := R.Y.known.centered 0 i
  rw [Flow.root,(system B).time.zero] at he
  rw [he]

include R in
theorem d_ne (hi : i ∈ people (ground y) L) (hk : k ∈ people (ground y) L)
    (hne : i ≠ k) :
    dev (ground y) L k - dev (ground y) L i ≠ 0 := by
  rw [R.d_eq hi,R.d_eq hk,sub_sub_sub_cancel_right,←sub_div]
  exact div_ne_zero (sub_ne_zero.mpr (R.Y.known.injective.ne hne.symm)) D.large.pos.ne'

theorem amp_lim (i : ℤ) : Tendsto (fun m => F.amp (R.s m) (R.index m i)) atTop
    (𝓝 (expand (hue y (0,i) 0))) := by
  have ht := (expand_at (R.finite i).1).tendsto.comp (R.reading 0 i 0)
  apply ht.congr'
  filter_upwards with m
  simp only [comp_apply,add_zero,paint_amp,expand_squash]

theorem height_lim (i : ℤ) :
    Tendsto (fun m => R.zval m i) atTop (𝓝 (Walking.height y i)) := by
  have ht := (expand_at (R.finite i).2).tendsto.comp (R.reading 0 i 1)
  apply ht.congr'
  filter_upwards with m
  simp only [comp_apply,add_zero,paint_level,expand_squash]

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
