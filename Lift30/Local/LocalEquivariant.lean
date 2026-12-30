module

public import Lift30.Local.LocalInvariant
public import Lift30.Local.LocalDisintegrate
/-!
# Equivariance of conditional measures and pullback of a compact extension

The original sample space can be arbitrary. Only the coded base and
the compact target are needed to construct a stationary probability.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {B Z Ω : Type*} [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace Ω]

def skewStep (T : B → B) (φ : B → Z → Z) (p : B × Z) := (T p.1,φ p.1 p.2)

theorem measurable_skewStep {T : B → B} {φ : B → Z → Z} (hT : Measurable T)
    (hφ : Measurable (Function.uncurry φ)) :
    Measurable (skewStep T φ) :=
  (hT.comp measurable_fst).prodMk hφ

theorem compProd_skew_preserving {μ : Measure B} [IsFiniteMeasure μ]
    {κ : Kernel B Z} [IsMarkovKernel κ] {T : B → B} {φ : B → Z → Z}
    (hT : MeasurePreserving T μ μ) (hφ : Measurable (Function.uncurry φ))
    (hk : ∀ᵐ b ∂μ, (κ b).map (φ b) = κ (T b)) :
    MeasurePreserving (skewStep T φ) (μ ⊗ₘ κ) (μ ⊗ₘ κ) := by
  have hm := measurable_skewStep hT.measurable hφ
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs, ← hT.lintegral_comp (Kernel.measurable_kernel_prodMk_left hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [hk] with b hb
  have hφb : Measurable (φ b) := hφ.comp measurable_prodMk_left
  rw [← hb,Measure.map_apply hφb (hs.preimage measurable_prodMk_left)]
  rfl

theorem kernel_skew_equivariant [MeasurableSpace.CountablyGenerated Z] {ρ : Measure B}
    [IsFiniteMeasure ρ] {κ : Kernel B Z} [IsMarkovKernel κ] {T S : B → B}
    {φ : B → Z → Z} (hT : MeasurePreserving T ρ ρ)
    (hS : Measurable S) (hST : Function.LeftInverse S T)
    (hφ : Measurable (Function.uncurry φ))
    (hU : MeasurePreserving (skewStep T φ) (ρ ⊗ₘ κ) (ρ ⊗ₘ κ)) :
    ∀ᵐ b ∂ρ, (κ b).map (φ b) = κ (T b) := by
  have hm : EvalMeasurable (fun b => κ b) := fun _ hs => κ.measurable_coe hs
  have hφb (b : B) : Measurable (φ b) := hφ.comp measurable_prodMk_left
  refine kernel_ae_eq (hm.push (fun _ => measure_ne_top _ _) hφ)
    (hm.comp hT.measurable) (fun _ => measure_ne_top _ _) ?_
  intro A hA V hV _
  have he : T ⁻¹' (S ⁻¹' V) = V := by
    ext b
    simp only [mem_preimage,hST b]
  have hs := (hV.preimage hS).prod hA
  have hk := hU.measure_preimage hs.nullMeasurableSet
  rw [Measure.compProd_apply (hs.preimage hU.measurable),
    Measure.compProd_apply_prod (hV.preimage hS) hA,
    ← hT.setLIntegral_comp_preimage (hV.preimage hS) (κ.measurable_coe hA),he] at hk
  refine Eq.trans ?_ hk
  rw [← lintegral_indicator hV]
  apply lintegral_congr
  intro b
  by_cases hb : b ∈ V
  · rw [indicator_of_mem hb,Measure.map_apply (hφb b) hA]
    congr 1
    ext z
    simp only [mem_preimage,mem_prod,skewStep,hST b,hb,true_and]
  rw [indicator_of_notMem hb]
  have hz : Prod.mk b ⁻¹' (skewStep T φ ⁻¹' ((S ⁻¹' V) ×ˢ A)) = ∅ := by
    ext z
    simp [skewStep,hST b,hb]
  rw [hz,measure_empty]

theorem condKernel_skew_equivariant [StandardBorelSpace Z] [Nonempty Z] {ρ : Measure B}
    [IsFiniteMeasure ρ] {π : Measure (B × Z)} [IsFiniteMeasure π] {T S : B → B}
    {φ : B → Z → Z} (hT : MeasurePreserving T ρ ρ)
    (hS : Measurable S) (hST : Function.LeftInverse S T)
    (hφ : Measurable (Function.uncurry φ))
    (hp : π.fst = ρ) (hU : MeasurePreserving (skewStep T φ) π π) :
    ∀ᵐ b ∂ρ, (π.condKernel b).map (φ b) = π.condKernel (T b) := by
  apply kernel_skew_equivariant hT hS hST hφ
  have hd := Measure.disintegrate π π.condKernel
  rw [hp] at hd
  rwa [hd]

end Directions.BandGap.Lift
