module

public import Directions.Rigidity.Mantle27DiscEnergy

/-!
# Compactly supported probabilities and continuous regularized energy
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

def plane (p : ProbabilityMeasure ↥K) : Measure ℂ :=
  Measure.map Subtype.val (p : Measure K)

instance plane_probability (p : ProbabilityMeasure ↥K) : IsProbabilityMeasure (plane p) := by
  constructor
  rw [plane,Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem plane_carried (hk : MeasurableSet K) (p : ProbabilityMeasure ↥K) : ∀ᵐ z ∂plane p, z ∈ K := by
  apply (ae_map_iff measurable_subtypeVal.aemeasurable hk).mpr
  exact ae_of_all _ fun x => x.property

omit [IsFiniteMeasure ν] in
theorem exists_plane [IsProbabilityMeasure ν] (hk : MeasurableSet K) (hn : ∀ᵐ w ∂ν, w ∈ K) :
    ∃ p : ProbabilityMeasure ↥K, plane p = ν := by
  have he : range (Subtype.val : K → ℂ) = K := by
    ext x
    simp
  have ht := MeasurableEmbedding.subtypeVal hk
  have hm := ht.map_comap ν
  rw [he,Measure.restrict_eq_self_of_ae_mem hn] at hm
  have hp : IsProbabilityMeasure (Measure.comap (Subtype.val : K → ℂ) ν) := by
    constructor
    have h₀ := congrArg (fun m : Measure ℂ => m univ) hm
    simpa only [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
      preimage_univ,measure_univ] using h₀
  exact ⟨⟨_,hp⟩,hm⟩

theorem energy_continuous (hk : IsCompact K) (hr : 0 < r) :
    Continuous (fun p : ProbabilityMeasure ↥K => energy r (plane p) (plane p)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f : ↥K × ↥K → ℝ := fun p => clipped r p.1 p.2
  have hf : Continuous f := (continuous_clipped hr).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd))
  have h₁ : Continuous (fun p : ProbabilityMeasure ↥K => p.prod p) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have he (p : ProbabilityMeasure ↥K) : energy r (plane p) (plane p) =
      ∫ z, f z ∂(p.prod p : Measure (↥K × ↥K)) := by
    rw [energy,plane,Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
      integral_map (measurable_subtypeVal.prodMap measurable_subtypeVal).aemeasurable
        (continuous_clipped hr).aestronglyMeasurable,ProbabilityMeasure.toMeasure_prod]
    rfl
  simp_rw [he]
  exact (ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace hf).comp h₁

end Disc

end Directions.Mantle
