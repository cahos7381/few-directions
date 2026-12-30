module

public import Lift30.Local.LocalGraph
public import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Extracting a measurable family of conditional mark laws

The graph measure is tilted by a strictly positive continuous
probability density on the rank domain. Division of compact tests by
that density is continuous and bounded and removes the tilt exactly.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {ν : Measure X}

theorem compact_real_test_tendsto {p : ι → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    (ht : Tendsto p l (𝓝 q)) {ψ : X → ℝ} (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (hp : ∀ x, 0 ≤ ψ x) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (ψ x) ∂(p n : Measure X)) l
      (𝓝 (∫⁻ x, ENNReal.ofReal (ψ x) ∂(q : Measure X))) := by
  let f : X → ℝ≥0 := fun x => ⟨ψ x,hp x⟩
  have hf : Continuous f := by
    have he : f = Real.toNNReal ∘ ψ := funext fun x => (Real.toNNReal_of_nonneg (hp x)).symm
    rw [he]
    exact continuous_real_toNNReal.comp hc
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport ψ) from hk)
    intro x hx
    apply subset_tsupport ψ
    intro he
    exact hx (NNReal.eq he)
  let F : BoundedContinuousFunction X ℝ≥0 :=
    ⟨⟨f,hf⟩,Metric.isBounded_range_iff.mp (hs.isCompact_range hf).isBounded⟩
  have he (x : X) : ENNReal.ofReal (ψ x) = (F x : ENNReal) :=
    ENNReal.ofReal_eq_coe_nnreal (hp x)
  simp_rw [he]
  exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp ht F

variable [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [SecondCountableTopology X] {ψ : X × Z → ℝ}

def GraphLimit (ν : Measure X) (l : Filter ι) (f : ι → X → Z) (L : X → Measure Z) : Prop :=
  ∀ ψ : X × Z → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (ψ (x,f n x)) ∂ν) l
      (𝓝 (∫⁻ x, ∫⁻ z, ENNReal.ofReal (ψ (x,z)) ∂L x ∂ν))

def RankDensity.untwist (h : RankDensity ν) (ψ : X × Z → ℝ) (p : X × Z) : ℝ :=
  ψ p/h.weight p.1

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [BorelSpace X] [SecondCountableTopology X] in
theorem RankDensity.continuous_untwist (h : RankDensity ν) (hc : Continuous ψ) :
    Continuous (h.untwist ψ) :=
  hc.div (h.continuous.comp continuous_fst) (fun p => (h.positive p.1).ne')

omit [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [BorelSpace X] [SecondCountableTopology X] in
theorem RankDensity.compact_untwist (h : RankDensity ν) (hk : HasCompactSupport ψ) :
    HasCompactSupport (h.untwist ψ) := by
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport ψ) from hk)
  intro p hp
  apply subset_tsupport ψ
  intro he
  exact hp (by rw [untwist,he,zero_div])

omit [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
  [BorelSpace X] [SecondCountableTopology X] in
theorem RankDensity.cancel_untwist (h : RankDensity ν) (ψ : X × Z → ℝ) (x : X) (z : Z) :
    ENNReal.ofReal (h.weight x)*ENNReal.ofReal (h.untwist ψ (x,z)) =
      ENNReal.ofReal (ψ (x,z)) := by
  rw [untwist,ENNReal.ofReal_div_of_pos (h.positive x),
    ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (h.positive x)).ne' ENNReal.ofReal_ne_top]

omit [SecondCountableTopology X] in
theorem RankDensity.graph_integral (h : RankDensity ν) (hc : Continuous ψ)
    {f : X → Z} (hf : Measurable f) :
    (∫⁻ p, ENNReal.ofReal (h.untwist ψ p) ∂(rankGraph h.probability f : Measure (X × Z))) =
      ∫⁻ x, ENNReal.ofReal (ψ (x,f x)) ∂ν := by
  have hm : Measurable (fun x => (x,f x)) := measurable_id.prodMk hf
  have hg := (h.continuous_untwist hc).measurable.ennreal_ofReal
  have hg' : Measurable (fun x => ENNReal.ofReal (h.untwist ψ (x,f x))) := hg.comp hm
  rw [rankGraph,ProbabilityMeasure.toMeasure_map,lintegral_map hg hm,
    probability,ProbabilityMeasure.coe_mk,lintegral_withDensity_eq_lintegral_mul _
      h.continuous.measurable.ennreal_ofReal hg']
  exact lintegral_congr_ae (ae_of_all _ fun x => h.cancel_untwist ψ x (f x))

omit [SecondCountableTopology X] in
theorem RankDensity.kernel_integral (h : RankDensity ν) (hc : Continuous ψ)
    {L : X → Measure Z} (hL : EvalMeasurable L) (hl : ∀ x, L x univ ≠ ⊤) :
    (∫⁻ x, ∫⁻ z, ENNReal.ofReal (h.untwist ψ (x,z)) ∂L x ∂(h.probability : Measure X)) =
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (ψ (x,z)) ∂L x ∂ν := by
  have hm := hL.integral hl (h.continuous_untwist hc).measurable.ennreal_ofReal
  rw [probability,ProbabilityMeasure.coe_mk,lintegral_withDensity_eq_lintegral_mul _
    h.continuous.measurable.ennreal_ofReal hm]
  refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
  rw [Pi.mul_apply,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae (ae_of_all _ fun z => h.cancel_untwist ψ x z)

variable [CompleteSpace X] [CompactSpace Z] [Nonempty Z]

theorem RankDensity.graph_subsequence (h : RankDensity ν) {f : ℕ → X → Z}
    (hf : ∀ n, Measurable (f n)) :
    ∃ (s : ℕ → ℕ) (L : X → Measure Z), StrictMono s ∧
      EvalMeasurable L ∧ (∀ x, L x univ = 1) ∧ GraphLimit ν atTop (f ∘ s) L := by
  obtain ⟨s,π,hs,hm,ht⟩ := rankGraph_subsequence h.probability hf
  let ρ := (π : Measure (X × Z))
  let L : X → Measure Z := ρ.condKernel
  have hL : EvalMeasurable L := fun _ hA => ρ.condKernel.measurable_coe hA
  have hl : ∀ x, L x univ = 1 := fun x => measure_univ
  refine ⟨s,L,hs,hL,hl,fun ψ hc hk hp => ?_⟩
  have hh := compact_real_test_tendsto ht (h.continuous_untwist hc)
    (h.compact_untwist hk) (fun p => div_nonneg (hp p) (h.positive _).le)
  have he := Measure.lintegral_condKernel (ρ := ρ)
    (h.continuous_untwist hc).measurable.ennreal_ofReal
  change (∫⁻ x, ∫⁻ z, ENNReal.ofReal (h.untwist ψ (x,z)) ∂L x ∂(π : Measure (X × Z)).fst) =
    ∫⁻ p, ENNReal.ofReal (h.untwist ψ p) ∂(π : Measure (X × Z)) at he
  rw [hm,h.kernel_integral hc hL (fun x => by rw [hl]; exact ENNReal.one_ne_top)] at he
  rw [← he] at hh
  exact hh.congr' (Eventually.of_forall fun n => h.graph_integral hc (hf (s n)))

end Directions.BandGap.Lift
