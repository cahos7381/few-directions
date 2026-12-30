/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSamples
public import Lift30.Local.LocalHorizontalTight
public import Lift30.Local.LocalSpatialLaw

/-!
# Removing a horizontal affine cocycle without selecting orbit representatives
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E] [ProperSpace E]
    [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω} {V : Ω → ℤ → E}
    {η : Ω → ProbabilityMeasure E} {P : Ω → Profile}

omit [IsProbabilityMeasure μ] in
theorem LocalHorizontal.sample_affine (hv : LocalHorizontal F μ V)
    (hη : Measurable (fun ω => (η ω : Measure E)))
    (hd : ∀ᵐ ω ∂μ, ∀ y : E, ∀ᵐ z ∂(η ω : Measure E), z ≠ y) :
    ∃ a b : Ω × (ℤ → E) → E, Measurable a ∧ Measurable b ∧
      ∀ᵐ p ∂sampleExtension μ V hη, a p ≠ 0 ∧ ∀ i, p.2 i = a p*V p.1 i+b p := by
  let a := fun p : Ω × (ℤ → E) => (p.2 1-p.2 0)/(V p.1 1-V p.1 0)
  let b := fun p : Ω × (ℤ → E) => p.2 0-a p*V p.1 0
  have hw (i : ℤ) : Measurable (fun p : Ω × (ℤ → E) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hx (i : ℤ) : Measurable (fun p : Ω × (ℤ → E) => V p.1 i) :=
    (hv.measurable i).comp measurable_fst
  have ha : Measurable a := ((hw 1).sub (hw 0)).div ((hx 1).sub (hx 0))
  have hb : Measurable b := (hw 0).sub (ha.mul (hx 0))
  refine ⟨a,b,ha,hb,?_⟩
  have hA : MeasurableSet {p | a p ≠ 0 ∧ ∀ i, p.2 i = a p*V p.1 i+b p} := by
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (measurableSet_eq_fun ha (measurable_const (a := 0))).compl.inter ?_
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hw i) ((ha.mul (hx i)).add hb)
  apply (ae_map_iff hv.measurable_markSample.aemeasurable hA).mpr
  apply Measure.ae_compProd_of_ae_ae (hA.preimage hv.measurable_markSample)
  filter_upwards [hd,hv.injective] with ω hd' hi
  rw [Kernel.prod_apply]
  have hne : ∀ᵐ z ∂(η ω : Measure E).prod (η ω : Measure E), z.2 ≠ z.1 := by
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
      measurable_fst).compl).mpr (Eventually.of_forall hd')
  change ∀ᵐ z ∂(η ω : Measure E).prod (η ω : Measure E), _
  filter_upwards [hne] with z hz
  have hu : V ω 1-V ω 0 ≠ 0 := sub_ne_zero.mpr (hi.ne one_ne_zero)
  have hz' := sub_ne_zero.mpr hz
  have he : a (markSample V (ω,z)) = (z.2-z.1)⁻¹ := by
    simp only [a,markSample,← sub_div,sub_sub_sub_cancel_right]
    field_simp
  refine ⟨he ▸ ?_,?_⟩
  · exact inv_ne_zero hz'
  intro i
  unfold b
  rw [he]
  simp only [markSample,div_eq_mul_inv]
  ring

theorem LocalHorizontal.stabilize (hv : LocalHorizontal F μ V) (hp : LocalRowLaw F μ P) :
    ∃ (ν : ProbabilityMeasure (Ω × (ℤ → E))) (a b : Ω × (ℤ → E) → E),
      LocalCover F (markFlow F E) μ (ν : Measure (Ω × (ℤ → E))) ∧
      MeasurePreserving Prod.fst (ν : Measure (Ω × (ℤ → E))) μ ∧
      StableHorizontal (markFlow F E) (ν : Measure (Ω × (ℤ → E))) Prod.snd ∧
      Measurable a ∧ Measurable b ∧
      ∀ᵐ p ∂(ν : Measure (Ω × (ℤ → E))), a p ≠ 0 ∧ ∀ i, p.2 i = a p*V p.1 i+b p := by
  obtain ⟨η,hη,ht⟩ := hv.law hp.stationary (hp.horizontal_tail hv)
  have hfst := hv.sample_projection hη
  have hs := hv.sample_preserving hp.stationary hη (ht.mono fun _ h => h.1)
  obtain ⟨a,b,ha,hb,he⟩ := hv.sample_affine hη (ht.mono fun _ h => h.2)
  have hν : IsProbabilityMeasure (sampleExtension μ V hη) := by
    constructor
    have hu := congrArg (fun ρ : Measure Ω => ρ univ) hfst.map_eq
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ,measure_univ] using hu
  refine ⟨⟨_,hν⟩,a,b,(markFlow_cover F E).cover hp.stationary hfst.quasiMeasurePreserving
    (fun t => hs t 0) (fun k => hs 0 k),hfst,?_,ha,hb,he⟩
  refine ⟨fun i => (measurable_pi_apply i).comp measurable_snd,?_,?_⟩
  · filter_upwards [hfst.quasiMeasurePreserving.ae hv.injective,he] with p hi hw i j hij
    rw [hw.2,hw.2] at hij
    exact hi (mul_left_cancel₀ hw.1 (add_right_cancel hij))
  intro t k
  exact Eventually.of_forall fun p i => by
    rw [markFlow_root,(markFlow_cover F E).relabel,markStep_read]

end Directions.BandGap.Lift

