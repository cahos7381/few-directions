/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintSpace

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

abbrev rowC (m : ℕ) (j : ℤ) := F.speedMark (R.s m) (R.t m+j)
abbrev rowR (m : ℕ) (j : ℤ) := F.factor (R.s m) (R.t m+j)

theorem r_lim (j : ℤ) : Tendsto (fun m => R.rowR m j) atTop (𝓝 (hue y (j,0) 3)) := by
  apply (R.reading j 0 3).congr'
  filter_upwards with m
  exact paint_factor ..

theorem s_lim (j : ℤ) :
    Tendsto (fun m => R.rowR m j * R.rowC m j) atTop (𝓝 (hue y (j,0) 4)) := by
  apply (R.reading j 0 4).congr'
  filter_upwards with m
  exact paint_product ..

theorem c_lim (hj : hue y (j,0) 3 ≠ 0) :
    Tendsto (fun m => R.rowC m j) atTop (𝓝 (rate y j)) := by
  apply ((R.s_lim j).div (R.r_lim j) hj).congr'
  filter_upwards [(R.r_lim j).eventually_ne hj] with m hm
  exact mul_div_cancel_left₀ _ hm

theorem rate_eq {c : ℝ} (ht : Tendsto (fun m => R.rowC m j) atTop (𝓝 c))
    (ha : ∀ᶠ m in atTop, R.t m+j ∈ labels x L) : rate y j = c := by
  have hw : Continuous Second.weight :=
    continuous_const.div (continuous_const.add continuous_id.abs) (by intros; positivity)
  have hr : hue y (j,0) 3 = Second.weight c := by
    apply tendsto_nhds_unique (R.r_lim j)
    apply ((hw.tendsto c).comp ht).congr'
    filter_upwards [ha] with m hm
    rw [rowR,factor,ite_eq_left hm]
    rfl
  exact tendsto_nhds_unique (R.c_lim (j:=j) (by rw [hr]; exact (Second.weight_pos c).ne')) ht

include R in
theorem active (hr : hue y 0 3 ≠ 0) : (0:ℤ) ∈ labels (ground y) L := by
  have ht := (R.save 0 0).snd_nhds.fst_nhds
  rw [nhds_discrete,tendsto_pure] at ht
  obtain ⟨m,hm,hh⟩ := (ht.and ((R.r_lim 0).eventually_ne hr)).exists
  apply (R.Y.live 0 0).mp
  rw [←hm,notice_live,live_at]
  by_contra hn
  exact hh (by rw [rowR,factor,ite_eq_right hn])

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
