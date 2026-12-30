/-
Few Directions Project. Apache-2.0.
-/
module
public import Lift30.Ranks.RankPreliminary

public import Lift30.Ranks.RankSplit

/-!
# Continuous observables of two-sided empirical laws
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

open Directions.LatticeGap Average

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [T1Space E]
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Ω : Type*} {T S : Ω → Ω} {F : Ω → K} {ω : Ω} {ν : ProbabilityMeasure K}

omit [T1Space E] in
theorem orbit_ray (ht : Tendsto (orbitLaw T F ω) atTop (𝓝 ν))
    {f : K → E} (hf : Continuous f) {Y : ℕ → E} (hY : ∀ n, Y n = f (F (T^[n] ω)))
    (g : BoundedContinuousFunction E ℝ) :
    Tendsto (ray (fun n => g (Y n))) atTop (𝓝 (∫ x, g x ∂(ν.map f : Measure E))) := by
  let w : C(K, ℝ) := ⟨fun x => g (f x), g.continuous.comp hf⟩
  rw [ProbabilityMeasure.toMeasure_map, integral_map hf.measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  apply (ProbabilityMeasure.tendsto_integral_of_compactSpace w ht).congr'
  filter_upwards with n
  rw [orbitLaw,integral_sample,card_range]
  simp only [ray,hY,Nat.cast_add,Nat.cast_one,w,ContinuousMap.coe_mk]

theorem centered_law (ht : Tendsto (orbitLaw T F ω) atTop (𝓝 ν))
    (hs : Tendsto (orbitLaw S F ω) atTop (𝓝 ν)) {f : K → E} (hf : Continuous f)
    {Y : ℤ → E} (hp : ∀ n : ℕ, Y n = f (F (T^[n] ω)))
    (hm : ∀ n : ℕ, Y (-(n:ℤ)) = f (F (S^[n] ω))) :
    Tendsto (rankLaw Y) atTop (𝓝 (ν.map f)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  apply (combine (fun i => g (Y i))
    (orbit_ray ht hf (Y:=fun n => Y n) hp g)
    (orbit_ray hs hf (Y:=fun n => Y (-(n:ℤ))) hm g)).congr'
  filter_upwards with n
  have hn : (ranks n).Nonempty := card_pos.mp (by simp)
  change _ = ∫ x, g x ∂(sample (ranks n) hn Y : Measure E)
  rw [integral_sample]

theorem law_of_orbits (ht : Tendsto (orbitLaw T F ω) atTop (𝓝 ν))
    (hs : Tendsto (orbitLaw S F ω) atTop (𝓝 ν)) (hn : NullSingletonClass (ν : Measure K))
    {f : K → ℝ} (hf : Continuous f) (hi : Function.Injective f) {Y : ℤ → ℝ}
    (hp : ∀ n : ℕ, Y n = f (F (T^[n] ω)))
    (hm : ∀ n : ℕ, Y (-(n:ℤ)) = f (F (S^[n] ω))) : Law Y := by
  refine ⟨_,?_,centered_law ht hs hf hp hm⟩
  constructor
  intro x
  rw [ProbabilityMeasure.map_apply' ν hf.measurable.aemeasurable (measurableSet_singleton x)]
  by_cases hh : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hh
    have he : f ⁻¹' {f y} = {y} := by ext z; simp [hi.eq_iff]
    rw [he]
    exact measure_singleton y
  have he : f ⁻¹' {x} = ∅ := by
    ext y
    exact iff_of_false (fun hy => hh ⟨y,hy⟩) (by simp)
  rw [he,measure_empty]

end Directions.BandGap.Lift.Rank
