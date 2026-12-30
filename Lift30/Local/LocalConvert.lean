/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalRechart
/-!
# Transport of local laws and clock charts
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Projective

open Rank LatticeGap

theorem map_ranks {E H : Type*} [MeasurableSpace E] [MeasurableSpace H] {f : E → H}
    (hf : Measurable f) (x : ℤ → E) (r : ℕ) :
    (rankLaw x r).map f = rankLaw (fun i => f (x i)) r := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [rankLaw_card _ _ _ (hf hs),rankLaw_card _ _ _ hs]
  rfl

theorem law_map {E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    [MeasurableSpace E] [MeasurableSpace H] [BorelSpace E] [BorelSpace H]
    {x : ℤ → E} {μ : ProbabilityMeasure E} (h : Tendsto (rankLaw x) atTop (𝓝 μ))
    {f : E → H} (hf : Continuous f) :
    ∃ ν : ProbabilityMeasure H, Tendsto (rankLaw (fun i => f (x i))) atTop (𝓝 ν) := by
  refine ⟨μ.map f,?_⟩
  simpa only [map_ranks hf.measurable] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf

theorem affine_law {K E : Type} [Field K] [NormedField E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {Q Q' : ℤ → K × K} {m : Matrix K} {c : K × K}
    (hm : ∀ i, Q' i = act m (Q i) + c) {φ : K →+* E} {μ : ProbabilityMeasure (E × E)}
    (h : Tendsto (rankLaw (fun i => (φ (Q i).1,φ (Q i).2))) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure (E × E),
      Tendsto (rankLaw (fun i => (φ (Q' i).1,φ (Q' i).2))) atTop (𝓝 ν) := by
  let f := fun z => act (extend φ m) z + image φ c
  have hf : Continuous f := by unfold f act;fun_prop
  have he (i : ℤ) : (φ (Q' i).1,φ (Q' i).2) = f (φ (Q i).1,φ (Q i).2) := by
    change image φ (Q' i) = act (extend φ m) (image φ (Q i)) + _
    rw [hm,image_add,act_extend]
  simp only [he]
  exact law_map h hf

theorem minor_cross {K J : Type*} [Field K] (x y : J → K) (i j : J) :
    clockMinor x y i j = - cross (x i,y i) (x j,y j) := by
  simp only [clockMinor,cross]
  ring

theorem convert_clock {K E J I : Type*} [Field K] [Field E] {φ : K →+* E}
    {D : I → K × K} {d : I → E} {m : Matrix K} {x y : J → K} {t : J → I}
    (hd : ∀ j, Ray (x j,y j) (act m (D (t j))))
    (h : ProjectiveClock φ (fun i => (D i).1) (fun i => (D i).2) d) :
    ProjectiveClock φ x y (fun j => d (t j)) := by
  obtain ⟨w,r,hr,hw,hc⟩ := h
  unfold Ray at hd
  choose c h₁ h₂ using hd
  have h₃ : φ (determinant m) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (determinant_ne m)
  refine ⟨fun j => φ (c j) * w (t j),r / φ (determinant m),div_ne_zero hr h₃,
    fun j => mul_ne_zero ((map_ne_zero_iff φ φ.injective).mpr (h₁ j)) (hw _),?_⟩
  intro i j
  have he := hc (t i) (t j)
  rw [minor_cross] at he
  simp only [Prod.mk.eta] at he
  rw [minor_cross,h₂,h₂,cross_smul,cross_act,map_neg,map_mul,map_mul,map_mul]
  rw [map_neg] at he
  field_simp
  linear_combination φ (c i) * φ (c j) * he

end Directions.BandGap.Lift.Projective
