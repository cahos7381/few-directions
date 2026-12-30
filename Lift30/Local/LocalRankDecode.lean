module

public import Lift30.Local.LocalPoint
public import Lift30.Local.LocalHorizontalLaw
public import Lift30.Flows.LawProperAxes

/-! # A measurable version of any diffuse two-sided rank limit -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Average

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem rank_map (u : ℤ → X) {f : X → Y} (hf : Measurable f) (n : ℕ) :
    (rankLaw u n).map f = rankLaw (f ∘ u) n := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro b
  have hn : (ranks n).Nonempty := card_pos.mp (by simp)
  rw [ProbabilityMeasure.toMeasure_map,integral_map_of_stronglyMeasurable hf
    b.continuous.stronglyMeasurable]
  change (∫ x, b (f x) ∂(sample (ranks n) hn u : Measure X)) =
    ∫ y, b y ∂(sample (ranks n) hn (f ∘ u) : Measure Y)
  rw [integral_sample,integral_sample]
  rfl

def DiffuseLimit (u : ℤ → X) :=
  ∃ ν : ProbabilityMeasure X, Tendsto (rankLaw u) atTop (𝓝 ν) ∧
    ∀ y : X, ∀ᵐ z ∂(ν : Measure X), z ≠ y

theorem DiffuseLimit.map {u : ℤ → X} (h : DiffuseLimit u) {f : X → Y}
    (hf : Continuous f) (hi : Function.Injective f) : DiffuseLimit (f ∘ u) := by
  obtain ⟨ν,ht,hd⟩ := h
  refine ⟨ν.map f,?_,?_⟩
  · simpa only [rank_map _ hf.measurable] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν ht hf
  intro y
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (p:=fun z => z ≠ y) hf.measurable.aemeasurable
    (measurableSet_singleton y).compl).mpr
  by_cases he : ∃ z, f z = y
  · obtain ⟨z,rfl⟩ := he
    exact (hd z).mono fun _ hx => hi.ne hx
  exact Eventually.of_forall fun z hz => he ⟨z,hz⟩

variable {E : Type*} [NormedField E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

def upperMoments (u : ℤ → E) (j : ℕ) : ℝ :=
  limsup (fun n => moments (rankLaw (OnePoint.some ∘ u) n) j) atTop

def empirical (u : ℤ → E) : ProbabilityMeasure E :=
  (decode (K:=OnePoint E) (upperMoments u)).map unpoint

theorem measurable_empirical : Measurable (fun u : ℤ → E => (empirical u : Measure E)) := by
  have hm : Measurable (upperMoments (E:=E)) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.limsup (f:=fun n u => moments (rankLaw (OnePoint.some ∘ u) n) j)
    intro n
    let g := TopologicalSpace.denseSeq C(OnePoint E,ℝ) j
    have hn : (ranks n).Nonempty := card_pos.mp (by simp)
    change Measurable (fun u : ℤ → E => ∫ x, g x ∂(sample (ranks n) hn
      (OnePoint.some ∘ u) : Measure (OnePoint E)))
    simp_rw [integral_sample]
    exact measurable_const.mul <| Finset.measurable_sum _ fun i _ =>
      g.continuous.measurable.comp (OnePoint.continuous_coe.measurable.comp
        (measurable_pi_apply i))
  exact (Measure.measurable_map unpoint measurable_unpoint).comp
    (measurable_subtypeVal.comp (measurable_decode.comp hm))

theorem empirical_eq {u : ℤ → E} {ν : ProbabilityMeasure E}
    (ht : Tendsto (rankLaw u) atTop (𝓝 ν)) : empirical u = ν := by
  have he : Tendsto (rankLaw (OnePoint.some ∘ u)) atTop (𝓝 (ν.map OnePoint.some)) := by
    simpa only [rank_map _ OnePoint.continuous_coe.measurable] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν ht OnePoint.continuous_coe
  have hu : upperMoments u = moments (ν.map OnePoint.some) := funext fun j =>
    (ProbabilityMeasure.tendsto_integral_of_compactSpace
      (TopologicalSpace.denseSeq C(OnePoint E,ℝ) j) he).limsup_eq
  have hx : decode (K:=OnePoint E) (upperMoments u) = ν.map OnePoint.some :=
    moments_embedding.injective ((decode_spec ⟨_,hu.symm⟩).trans hu)
  rw [empirical,hx,probability_map_comp _ OnePoint.continuous_coe.measurable measurable_unpoint,
    show unpoint ∘ (OnePoint.some : E → OnePoint E) = id from funext unpoint_some,
    probability_map_id]

theorem horizontal_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℤ → E}
    (hm : ∀ i, Measurable (fun ω => V ω i))
    (hv : ∀ᵐ ω ∂μ, DiffuseLimit (V ω)) : LocalHorizontalLaw μ V := by
  refine ⟨empirical ∘ V,measurable_empirical.comp (Measurable.of_eval hm),?_⟩
  filter_upwards [hv] with ω hw
  obtain ⟨ν,ht,hd⟩ := hw
  rw [Function.comp_apply,empirical_eq ht]
  exact ⟨ht,hd⟩

end Spatial
end Directions.BandGap.Lift
