module

public import Lift30.Ranks.RigidityLaw
public import Lift30.Flows.LabelProduce

/-! # Compact velocity laws and the heavy-label construction -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Row

abbrev Speed := Set.Icc (-1:ℝ) 1

def Spatial.of_speed {v : ℤ → ℝ} {a : ℤ → Speed}
    (ha : ∀ i, (a i:ℝ) = v i) {ξ : ProbabilityMeasure Speed}
    (hd : NullSingletonClass (ξ:Measure Speed)) (hl : RowLaw a (ξ:Measure Speed)) :
    Spatial v Speed where
  mark := a
  p := ⟨Subtype.val,continuous_subtypeVal⟩
  μ := ξ
  agrees := ha
  law := hl
  diffuse := by
    constructor
    intro x
    change ((ξ:Measure Speed).map (fun y : Speed => (y:ℝ))) {x} = 0
    rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton _)]
    by_cases hx : x ∈ Set.Icc (-1:ℝ) 1
    · let p : Speed := ⟨x,hx⟩
      have he : (fun y : Speed => (y:ℝ)) ⁻¹' {x} = {p} := by
        ext y
        exact ⟨fun hy => Subtype.ext hy,fun hy => congrArg Subtype.val hy⟩
      rw [he]
      exact measure_singleton p
    · have he : (fun y : Speed => (y:ℝ)) ⁻¹' {x} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro y hy
        exact hx ((show (y:ℝ)=x from hy) ▸ y.property)
      rw [he,measure_empty]
  bounded := by
    change ∀ᵐ x ∂((ξ:Measure Speed).map (fun y : Speed => (y:ℝ))), x ∈ Set.Icc (-1:ℝ) 1
    apply (ae_map_iff (p:=fun x => x ∈ Set.Icc (-1:ℝ) 1) measurable_subtypeVal.aemeasurable
      measurableSet_Icc).mpr
    exact Eventually.of_forall fun y => y.property

end Lift30.Row

namespace Lift30.Second

variable {K J : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {u τ : ℤ → ℝ} {ν : ProbabilityMeasure (World K)}
  {S : Scene R w u τ J}

theorem Scene.conclusions_of_laws (hB : Base R w) (ht : Row.Trend τ 1)
    (hs : (flow K).Single w) (hg : Generous R w)
    {a : ℤ → Row.Speed} (ha : ∀ i, (a i:ℝ) = R.velocity w i)
    {ξ : ProbabilityMeasure Row.Speed} (hd : NullSingletonClass (ξ:Measure Row.Speed))
    (hl : Row.RowLaw a (ξ:Measure Row.Speed)) (hS : SquareInput R w ν) :
    Conclusions S := by
  have hf := S.full_of_single hB hs
  exact S.conclusions hB ht hf (fun _ hρ => hg.supply hB S ht hf hρ)
    (Row.Spatial.of_speed ha hd hl) hS

end Lift30.Second
