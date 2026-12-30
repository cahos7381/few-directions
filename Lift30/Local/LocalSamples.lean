/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalStableSpace
public import Lift30.Local.LocalRankRelabel
public import Lift30.Local.LocalDisintegrate

/-!
# Two independent samples from a diffuse empirical law
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average Directions.LatticeGap ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E] [ProperSpace E]
    [BorelSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω} {V : Ω → ℤ → E}
    {η : Ω → ProbabilityMeasure E}

def markSample (V : Ω → ℤ → E) (p : Ω × E × E) : Ω × (ℤ → E) :=
  (p.1,fun i => (V p.1 i-p.2.1)/(p.2.2-p.2.1))

omit [IsProbabilityMeasure μ] in
theorem LocalHorizontal.measurable_markSample (hv : LocalHorizontal F μ V) :
    Measurable (markSample V) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  exact (((hv.measurable i).comp measurable_fst).sub measurable_snd.fst).div
    (measurable_snd.snd.sub measurable_snd.fst)

def markKernel (hη : Measurable (fun ω => (η ω : Measure E))) : Kernel Ω E :=
  ⟨fun ω => (η ω : Measure E),hη⟩

instance markKernel_markov (hη : Measurable (fun ω => (η ω : Measure E))) :
    IsMarkovKernel (markKernel hη) :=
  ⟨fun ω => show IsProbabilityMeasure (η ω : Measure E) from inferInstance⟩

def sampleExtension (μ : Measure Ω) (V : Ω → ℤ → E)
    (hη : Measurable (fun ω => (η ω : Measure E))) : Measure (Ω × (ℤ → E)) :=
  (μ ⊗ₘ ((markKernel hη).prod (markKernel hη))).map (markSample V)

theorem LocalHorizontal.sample_projection (hv : LocalHorizontal F μ V)
    (hη : Measurable (fun ω => (η ω : Measure E))) :
    MeasurePreserving Prod.fst (sampleExtension μ V hη) μ := by
  refine ⟨measurable_fst,?_⟩
  rw [sampleExtension,Measure.map_map measurable_fst hv.measurable_markSample]
  exact Measure.fst_compProd _ _

omit [ProperSpace E] [IsProbabilityMeasure μ] in
theorem LocalHorizontal.sample_equivariant (hv : LocalHorizontal F μ V)
    (hs : F.Stationary μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (rankLaw (V ω)) atTop (𝓝 (η ω))) (t k : ℤ) :
    ∀ᵐ ω ∂μ, ∃ f : E → E,
      MeasurePreserving f (η ω : Measure E) (η (F.root ω t k) : Measure E) ∧
      ∀ p : E × E, markStep F t k (markSample V (ω,p)) =
        markSample V (F.root ω t k,Prod.map f f p) := by
  filter_upwards [hv.shift t k,ht,(hs.root t k).quasiMeasurePreserving.ae ht] with ω he hu hw
  obtain ⟨a,b,ha,he⟩ := he
  let f (x : E) := a*x+b
  have hf : Continuous f := (continuous_const.mul continuous_id).add continuous_const
  have hb (i) : |F.relabel ω t k i-i| ≤ |t|+|k| := by
    rw [Flow.relabel_apply]
    have h := abs_le.mp (F.displacement ω t i)
    have h' := abs_le.mp (le_refl |k|)
    rw [abs_le]
    omega
  have hm := Spatial.rank_map_relabel hu hf (F.relabel ω t k) hb he
  refine ⟨f,⟨hf.measurable,?_⟩,?_⟩
  · rw [← ProbabilityMeasure.toMeasure_map,tendsto_nhds_unique hm hw]
  intro p
  refine Prod.ext rfl ?_
  funext i
  obtain ⟨j,rfl⟩ := (F.relabel ω t k).surjective i
  rw [show F.relabel ω t k j = F.relabel (markSample V (ω,p)).1 t k j from rfl,
    markStep_read]
  change (V ω j-p.1)/(p.2-p.1) =
    (V (F.root ω t k) (F.relabel ω t k j) - (a*p.1+b))/(a*p.2+b-(a*p.1+b))
  rw [he,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ ha]

theorem LocalHorizontal.sample_preserving (hv : LocalHorizontal F μ V)
    (hs : F.Stationary μ) (hη : Measurable (fun ω => (η ω : Measure E)))
    (ht : ∀ᵐ ω ∂μ, Tendsto (rankLaw (V ω)) atTop (𝓝 (η ω))) (t k : ℤ) :
    MeasurePreserving (markStep F t k) (sampleExtension μ V hη) (sampleExtension μ V hη) := by
  have hm := measurable_markStep (E := E) hs t k
  have hv' := hv.measurable_markSample
  let κ := (markKernel hη).prod (markKernel hη)
  refine ⟨hm,?_⟩
  unfold sampleExtension
  ext A hA
  rw [Measure.map_apply hm hA,Measure.map_apply hv' (hA.preimage hm),Measure.map_apply hv' hA,
    Measure.compProd_apply ((hA.preimage hm).preimage hv'),Measure.compProd_apply (hA.preimage hv')]
  rw [← (hs.root t k).lintegral_comp
    (Kernel.measurable_kernel_prodMk_left (κ := κ) (hA.preimage hv'))]
  apply lintegral_congr_ae
  filter_upwards [hv.sample_equivariant hs ht t k] with ω hw
  obtain ⟨f,hf,he⟩ := hw
  have hp : MeasurePreserving (Prod.map f f) (κ ω) (κ (F.root ω t k)) := by
    simp only [κ,Kernel.prod_apply]
    exact hf.prod hf
  change κ ω _ = κ (F.root ω t k) _
  rw [← hp.map_eq,Measure.map_apply hp.measurable
    ((hA.preimage hv').preimage measurable_prodMk_left)]
  congr 1
  ext p
  simp only [mem_preimage,he]

end Directions.BandGap.Lift

