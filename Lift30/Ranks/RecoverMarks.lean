module

public import Lift30.Ranks.RecoverMove
public import Lift30.Ranks.RecoverScale

/-! # Recovery of injective stationary marks

The original limiting horizontal marks may be completely collapsed. -/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Flow Ω} {V : Ω → ℤ → ℝ} {R : Ω → Ratios}

namespace Recover

theorem eligible (hm : F.Marked μ V R) (hs : F.Stationary μ)
    (ht : ∀ᵐ ω ∂μ, F.Single ω) (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) :
    ∀ᵐ ω ∂μ, Eligible F ω (R ω) := by
  filter_upwards [ht,hs.drifts,hi,hm.drawing,between hs,windows hs,peaks hm hs]
    with ω ht' hd hi' hy hb hw hp
  obtain ⟨t,X,U,hr,ho,he,_⟩ := hy
  have hg : Picture F ω (R ω) t X U := ⟨hr,ho,he⟩
  have hc := Flow.Travelling.complete (F:=F) (ω:=ω) hd hi'
  let d := hc.diagram ht'
  have hD : d.Drifts (F.speed ω) := hd
  refine ⟨ht',hd,hi',hb hi',hp ?_,t,X,U,hg⟩
  exact maximum (hb hi') hi' (hw d rfl hD) (F.speed_bound ω) (F.initial ω) hD
    (hg.ranked hc ht') hr (hg.realizes hc ht')

omit [IsFiniteMeasure μ] in
theorem horizontal (hm : F.Marked μ V R) (hs : F.Stationary μ)
    (he : ∀ᵐ ω ∂μ, Eligible F ω (R ω)) :
    LocalHorizontal F μ (chart F R) := by
  refine ⟨measurable_chart hs hm.ratios,he.mono fun _ hx => hx.injective,?_⟩
  intro t k
  filter_upwards [he,(hs.root t k).quasiMeasurePreserving.ae he,hm.shift t k] with ω h₁ h₂ h₃
  exact h₁.change h₂ h₃.2

end Recover

open Recover

theorem Flow.Marked.recover (hm : F.Marked μ V R) (hs : F.Stationary μ)
    (ht : ∀ᵐ ω ∂μ, F.Single ω) (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) :
    ∃ X, F.Marked μ X R ∧ ∀ᵐ ω ∂μ, Injective (X ω) := by
  have he := eligible hm hs ht hi
  obtain ⟨X,hX,hstep,hx⟩ := recover_scale (horizontal hm hs he)
    (he.mono fun _ h => h.opposite) hs hi
  refine ⟨X,⟨hX,hm.ratios,?_,?_⟩,?_⟩
  · intro t k
    filter_upwards [hstep t k,hm.shift t k] with ω hw hr
    exact ⟨hw,hr.2⟩
  · filter_upwards [he,hx] with ω hw ha
    obtain ⟨a,b,ha,hb⟩ := ha
    exact hw.drawing ha hb
  filter_upwards [he,hx] with ω hw ha i j hij
  obtain ⟨a,b,ha,hb⟩ := ha
  rw [hb,hb] at hij
  exact hw.injective (mul_left_cancel₀ ha.ne' (add_right_cancel hij))

end Directions.BandGap.Lift.Rank
