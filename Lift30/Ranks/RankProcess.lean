/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankSource

/-!
# The stationary process of normalized rows
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Source

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Ω → Profile}

theorem normal (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) :
    ∀ᵐ ω ∂μ, (P ω).Normal := by
  have ht := h.timed hr
  have hs := (h.space_law hr ht).calibrated (h.marks_law hr)
  filter_upwards [ht,hs] with ω hw he
  exact hw.normalize (he _ hw.2)

theorem process (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) :
    Tail.Process μ (fun ω => (P ω).grid) (fun ω => (P ω).V) (fun ω => (P ω).U) := by
  refine ⟨h.rank,h.measurable_speed,h.measurable_U,?_⟩
  intro w
  obtain ⟨f,hf,hm⟩ := h.move w
  have hn := h.normal hr
  refine ⟨f,hf,?_⟩
  filter_upwards [hr,hn,hf.quasiMeasurePreserving.ae hn,hm] with ω hw hp hq he
  obtain ⟨e,he⟩ := he
  exact ⟨e,_,_,he.motion hp hq hw⟩

theorem rows (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) :
    ∀ᵐ ω ∂μ, Law (P ω).V →
      Tail.Preliminary (P ω).grid (P ω).V (P ω).U (P ω).T ∧
      Tail.Readback (P ω).grid (P ω).V (P ω).U (P ω).T := by
  filter_upwards [hr,h.normal hr] with ω hw hn
  exact hn.rows hw

theorem clock_motion (h : Source μ P) (hr : ∀ᵐ ω ∂μ, (P ω).Ready) (w : Tail.Window) :
    ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
      ∀ᵐ ω ∂μ, (∀ j, (P (f ω)).T j = (P ω).T (w.1+j)-(P ω).T w.1) ∧
        ∃ e b, Tail.Motion (P ω).grid (P (f ω)).grid (P ω).V (P ω).U
          (P (f ω)).V (P (f ω)).U w e ((P ω).T w.1) b := by
  obtain ⟨f,hf,hm⟩ := h.move w
  have hn := h.normal hr
  refine ⟨f,hf,?_⟩
  filter_upwards [hr,hn,hf.quasiMeasurePreserving.ae hn,hm] with ω hw hp hq he
  obtain ⟨e,he⟩ := he
  exact ⟨he.tick hp hq,e,_,he.motion hp hq hw⟩

end Directions.BandGap.Lift.Rank.Source

