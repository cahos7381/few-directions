module

public import Lift30.Local.LocalEquivariant
/-!
# Stationary extension over a coded factor

The extension preserves simultaneous spatial and temporal stationarity.
It still projects to the chosen law on the factor crossed with the fiber.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B}
    {T R : Ω → Ω} {σ τ : B → B} {φ : B → Z → Z}

omit [IsProbabilityMeasure μ] in
theorem preserve_factor (hb : Measurable b) (hT : MeasurePreserving T μ μ)
    (hσ : Measurable σ) (he : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω)) :
    MeasurePreserving σ (μ.map b) (μ.map b) := by
  refine ⟨hσ,?_⟩
  rw [Measure.map_map hσ hb,← Measure.map_congr (show b ∘ T =ᵐ[μ] σ ∘ b from he),
    ← Measure.map_map hb hT.measurable,hT.map_eq]

theorem compProd_comap_factor {ρ : Measure B} [IsProbabilityMeasure ρ]
    (hb : MeasurePreserving b μ ρ) (κ : Kernel B Z) [IsMarkovKernel κ] :
    MeasurePreserving (fun p : Ω × Z => (b p.1,p.2))
      (μ ⊗ₘ κ.comap b hb.measurable) (ρ ⊗ₘ κ) := by
  have hm : Measurable (fun p : Ω × Z => (b p.1,p.2)) :=
    (hb.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs,← hb.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  rfl

theorem compProd_pull_stationary {ρ : Measure B} (hb : MeasurePreserving b μ ρ)
    (hT : MeasurePreserving T μ μ) (ht : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω))
    (hφ : Measurable (Function.uncurry φ))
    {κ : Kernel B Z} [IsMarkovKernel κ]
    (hk : ∀ᵐ x ∂ρ, (κ x).map (φ x) = κ (σ x)) :
    MeasurePreserving (skewStep T (φ ∘ b))
      (μ ⊗ₘ κ.comap b hb.measurable) (μ ⊗ₘ κ.comap b hb.measurable) := by
  apply compProd_skew_preserving hT
  · exact hφ.comp ((hb.measurable.comp measurable_fst).prodMk measurable_snd)
  filter_upwards [ht,hb.quasiMeasurePreserving.ae hk] with ω he hω
  simpa only [Kernel.comap_apply,Function.comp_apply,he] using hω

theorem pull_stationary_extension [StandardBorelSpace Z] [Nonempty Z]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {π : Measure (B × Z)} [IsProbabilityMeasure π]
    (hb : MeasurePreserving b μ ρ) (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (ht : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω)) (hr : ∀ᵐ ω ∂μ, b (R ω) = b ω)
    (hσ : MeasurePreserving σ ρ ρ) (hτ : Measurable τ) (hτσ : Function.LeftInverse τ σ)
    (hφ : Measurable (Function.uncurry φ))
    (hp : π.fst = ρ) (hπ : MeasurePreserving (skewStep σ φ) π π) :
    ∃ ν : ProbabilityMeasure (Ω × Z), MeasurePreserving Prod.fst (ν : Measure (Ω × Z)) μ ∧
      MeasurePreserving (fun p : Ω × Z => (b p.1,p.2)) (ν : Measure (Ω × Z)) π ∧
      MeasurePreserving (skewStep T (φ ∘ b)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) ∧
      MeasurePreserving (skewStep R (fun _ => id)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) := by
  have hk := condKernel_skew_equivariant hσ hτ hτσ hφ hp hπ
  let κ := π.condKernel.comap b hb.measurable
  refine ⟨⟨μ ⊗ₘ κ,inferInstance⟩,⟨measurable_fst,Measure.fst_compProd _ _⟩,?_,
    compProd_pull_stationary hb hT ht hφ hk,?_⟩
  · have hd := Measure.disintegrate π π.condKernel
    rw [hp] at hd
    have hh := compProd_comap_factor hb π.condKernel
    rw [hd] at hh
    exact hh
  apply compProd_skew_preserving hR measurable_snd
  filter_upwards [hr] with ω hω
  simp only [κ,Kernel.comap_apply,hω,Measure.map_id]

variable [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [MetricSpace Z] [CompactSpace Z]
    [BorelSpace Z] [Nonempty Z]

theorem coded_stationary_extension
    (hb : Measurable b) (hT : MeasurePreserving T μ μ) (hR : MeasurePreserving R μ μ)
    (ht : ∀ᵐ ω ∂μ, b (T ω) = σ (b ω)) (hr : ∀ᵐ ω ∂μ, b (R ω) = b ω)
    (hσ : Continuous σ) (hτ : Measurable τ) (hτσ : Function.LeftInverse τ σ)
    (hφ : Continuous (Function.uncurry φ)) :
    ∃ ν : ProbabilityMeasure (Ω × Z), MeasurePreserving Prod.fst (ν : Measure (Ω × Z)) μ ∧
      MeasurePreserving (skewStep T (φ ∘ b)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) ∧
      MeasurePreserving (skewStep R (fun _ => id)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) := by
  let ρ : ProbabilityMeasure B :=
    ⟨μ.map b,(Measure.isProbabilityMeasure_map_iff hb.aemeasurable).mpr inferInstance⟩
  have hs : MeasurePreserving σ (ρ : Measure B) (ρ : Measure B) :=
    preserve_factor hb hT hσ.measurable ht
  have hu : Continuous (skewStep σ φ) := (hσ.comp continuous_fst).prodMk hφ
  obtain ⟨π,hp,hπ⟩ := compact_skew_invariant hs hu (fun _ => rfl)
  have hf : MeasurePreserving b μ (ρ : Measure B) := ⟨hb,rfl⟩
  obtain ⟨ν,hν,_,h₁,h₂⟩ :=
    pull_stationary_extension hf hT hR ht hr hs hτ hτσ hφ.measurable hp hπ
  exact ⟨ν,hν,h₁,h₂⟩

end Directions.BandGap.Lift
