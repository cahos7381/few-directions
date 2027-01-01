/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.PowerCases
public import Power31.Repeated.ObserverRepeated
public import Power31.Scales.TransferGrowth
public import Power31.Localization.SeatLocalization
public import Power31.Localization.SeatSupply
public import Power31.Two.TwoFinish

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring
open Projection (spot point point_place place_live live Wide pairs Clean pair_iff)

open Angles

variable {B : ℝ} {D : ℕ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Boards.reduce (hb : Boards P B) (ht : Tendsto φ atTop atTop) : Boards (P ∘ φ) B :=
  ⟨fun n => hb.large (φ n),fun n => hb.regular (φ n),fun n => hb.bounded (φ n),
    hb.size.comp ht,fun n => hb.count_pos (φ n),hb.count_size.comp ht,fun n => hb.rate (φ n)⟩

theorem slow_reduce (hs : SlowLines P D) (ht : Tendsto φ atTop atTop) : SlowLines (P ∘ φ) D := by
  obtain ⟨b,hb,hb'⟩ := hs.bound
  exact ⟨⟨b ∘ φ,fun n => hb (φ n),fun r => ht.eventually (hb' r)⟩,fun n => hs.count (φ n)⟩

theorem trace_reduce (hh : ThinTraces P) (ht : Tendsto φ atTop atTop) : ThinTraces (P ∘ φ) :=
  fun r => ht.eventually (hh r)

/-- No support conditions on the ordered observation family are needed. -/
theorem Boards.observer_estimates (hb : Boards P B) (hs : SlowLines P D)
    (ht : ThinTraces P) (ha : Polar.AngularBudget) : LineSmall P ∧ RatioSmall P := by
  obtain ⟨b,hl,hs'⟩ := hs.bound
  have hu : ScaleChoice P b := ha.choice hb.regular hl hs' hb.size (TwoObserver.Selection.localization hb hs ht)
  exact ⟨hu.line hb.regular hl hs.count,hu.ratio hb.regular hl hs.count⟩

theorem Weak.exclude_dual (e : Weak h φ ν) (hs : SlowLines P D) (ht : ThinTraces P)
    (ha : Polar.AngularBudget) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬TwoCase x := by
  have hf := e.increasing.tendsto_atTop
  have hb := h.reduce hf
  have hs' := slow_reduce hs hf
  have ht' := trace_reduce ht hf
  obtain ⟨hl,hr⟩ := hb.observer_estimates hs' ht' ha
  exact e.two_impossible hs ht (fun _ _ hR => TwoObserver.Selection.supply hb hs' ht' hl hr hR)

theorem Weak.exclude_repeat (e : Weak h φ ν) (hs : SlowLines P D) (ht : ThinTraces P)
    (ha : Polar.AngularBudget) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬RepeatCase x := by
  obtain ⟨hl,hr⟩ := h.observer_estimates hs ht ha
  filter_upwards [e.three_distinct hs (of_small hr hl)] with x hi hx
  exact hx.2.1 (hi hx.1)

/-- With the angular budget, only the injective speed alternative remains. -/
theorem of_injective (hd : 2 ≤ D) (ha : Polar.AngularBudget)
    (hi : Excluded D SimpleBreak) : PowerChief D :=
  of_exclusions hd (fun e h t => e.exclude_dual h t ha)
    (fun e h t => e.exclude_repeat h t ha) hi

end Directions.BandGap.Lift.Rank.Wild.Drawing
