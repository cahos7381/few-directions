/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalEscape
public import Lift30.Local.LocalFlagAvoid
public import Lift30.Flows.Axis

/-!
# Recurrence forces a stationary measure seeing the indicated fiber set

The process and its coded shift need not be ergodic. Only the compact
fiber and the alphabet require a topology.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Average

variable {Ω B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B}
    {D : Ω → ℤ → Z} {T R : Ω → Ω} {φ : B → Z → Z}

def FiberNull (μ : Measure Ω) (T R : Ω → Ω) (f : Ω → Z → Z) (A : Set Z) : Prop :=
  ∀ ν : ProbabilityMeasure (Ω × Z), MeasurePreserving Prod.fst (ν : Measure (Ω × Z)) μ →
    MeasurePreserving (skewStep T f) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) →
    MeasurePreserving (skewStep R (fun _ => id)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) →
    (ν : Measure (Ω × Z)) (Prod.snd ⁻¹' A) = 0

def sampleLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X]
    (f : Ω → X) (hf : Measurable f) : ProbabilityMeasure X :=
  ⟨μ.map f,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩

theorem sampleLaw_step (hT : MeasurePreserving T μ μ) {X : Type*} [MeasurableSpace X]
    {U : X → X} (hU : Measurable U) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ ω ∂μ, U (f ω) = g (T ω)) :
    (sampleLaw μ f hf).map U = sampleLaw μ g hg := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map f).map U = μ.map g
  rw [Measure.map_map hU hf,Measure.map_congr (show U ∘ f =ᵐ[μ] g ∘ T from he),
    ← Measure.map_map hg hT.measurable,hT.map_eq]

variable [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [MetricSpace Z]
    [CompactSpace Z] [BorelSpace Z] {σ τ : B → B} {U V : B × Z → B × Z}
    {A : Set Z} {ρ : ProbabilityMeasure B}

theorem InvariantNull.two_sided (h : InvariantNull ρ U (Prod.snd ⁻¹' A))
    (hU : Continuous U) (hV : Continuous V) (hUV : Function.LeftInverse U V)
    (hA : IsClosed A) {m : ℤ → ProbabilityMeasure (B × Z)}
    (hm : ∀ i, (m i).map Prod.fst = ρ)
    (hpos : ∀ i, (m i).map U = m (i-1)) (hneg : ∀ i, (m i).map V = m (i+1)) :
    Tendsto (fun n => axisMean 1 n
      (fun i => (m i : Measure (B × Z)).real (Prod.snd ⁻¹' A))) atTop (𝓝 0) := by
  have hs := hA.preimage (continuous_snd (X := B))
  apply axisMean_zero_both (fun _ => measureReal_nonneg)
  · exact (h.reverse hU.measurable hUV).escape_mean (m := fun n : ℕ => m n) hV hs
      (fun n => hm n) (fun n => by simp only [hneg,Nat.cast_succ])
  exact h.escape_mean (m := fun n : ℕ => m (-(n:ℤ))) hU hs
    (fun n => hm _) (fun n => by simp only [hpos,Nat.cast_succ,neg_add,sub_eq_add_neg])

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] in
theorem FiberNull.coded [Nonempty Z] (h : FiberNull μ T R (φ ∘ b) A)
    (hA : IsClosed A)
    (hb : MeasurePreserving b μ (ρ : Measure B))
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (ht : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω)) (hr : ∀ᵐ ω ∂μ, b (R ω) = b ω)
    (hσ : MeasurePreserving σ (ρ : Measure B) (ρ : Measure B))
    (hτ : Measurable τ) (hτσ : Function.LeftInverse τ σ)
    (hφ : Measurable (Function.uncurry φ)) :
    InvariantNull ρ (skewStep σ φ) (Prod.snd ⁻¹' A) := by
  intro π hp hπ
  obtain ⟨ν,hν,hb',ht',hr'⟩ := pull_stationary_extension hb hT hR ht hr
    hσ hτ hτσ hφ hp hπ
  rw [← hb'.measure_preimage (hA.measurableSet.preimage measurable_snd).nullMeasurableSet]
  exact h ν hν ht' hr'

theorem FiberNull.coded_mean [Nonempty Z] (h : FiberNull μ T R (φ ∘ b) A)
    (hA : IsClosed A) (hb : Measurable b)
    (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (ht : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω)) (hr : ∀ᵐ ω ∂μ, b (R ω) = b ω)
    (hσ : Continuous σ) (hτ : Measurable τ) (hτσ : Function.LeftInverse τ σ)
    (hφ : Continuous (Function.uncurry φ)) (hV : Continuous V)
    (huv : Function.LeftInverse (skewStep σ φ) V)
    (hvu : Function.LeftInverse V (skewStep σ φ))
    (hD : ∀ i, Measurable (fun ω => D ω i))
    (he : ∀ i, ∀ᵐ ω ∂μ, φ (b ω) (D ω i) = D (T ω) (i-1)) :
    Tendsto (fun n => axisMean 1 n (fun i => μ.real {ω | D ω i ∈ A})) atTop (𝓝 0) := by
  let ρ := sampleLaw μ b hb
  let m (i : ℤ) := sampleLaw μ (fun ω => (b ω,D ω i)) (hb.prodMk (hD i))
  have hbp : MeasurePreserving b μ (ρ : Measure B) := ⟨hb,rfl⟩
  have hs : MeasurePreserving σ (ρ : Measure B) (ρ : Measure B) :=
    preserve_factor hb hT hσ.measurable ht
  have hnull := h.coded hA hbp hT hR ht hr hs hτ hτσ hφ.measurable
  have hu : Continuous (skewStep σ φ) := (hσ.comp continuous_fst).prodMk hφ
  have hm (i : ℤ) : (m i).map Prod.fst = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map (fun ω => (b ω,D ω i))).map Prod.fst = μ.map b
    rw [Measure.map_map measurable_fst (hb.prodMk (hD i))]
    rfl
  have hpos (i : ℤ) : (m i).map (skewStep σ φ) = m (i-1) := by
    apply sampleLaw_step hT hu.measurable
    filter_upwards [ht,he i] with ω hω hi
    exact Prod.ext hω.symm hi
  have hneg (i : ℤ) : (m i).map V = m (i+1) := by
    have hi := hpos (i+1)
    rw [add_sub_cancel_right] at hi
    rw [← hi,probability_map_comp _ hu.measurable hV.measurable,
      show V ∘ skewStep σ φ = id from funext hvu,probability_map_id]
  have hq (i : ℤ) : (m i : Measure (B × Z)).real (Prod.snd ⁻¹' A) =
      μ.real {ω | D ω i ∈ A} := by
    change (μ.map (fun ω => (b ω,D ω i))).real (Prod.snd ⁻¹' A) = _
    rw [Measure.real_def,Measure.map_apply (hb.prodMk (hD i))
      (hA.measurableSet.preimage measurable_snd)]
    rfl
  simpa only [hq] using hnull.two_sided hu hV huv hA hm hpos hneg

end Directions.BandGap.Lift
