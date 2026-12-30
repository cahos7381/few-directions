module

public import Lift30.Local.LocalCompare

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Bounded continuous tests with countably many cutoffs

The base measure can be infinite. Each weight defines a finite portion,
and almost every point belongs to at least one such portion.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MeasurableSpace
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {L M : X → Measure Z}

def jointLaw (ν : Measure X) (L : X → Measure Z) : Measure (X × Z) :=
  ν.bind (fun x => (L x).map (Prod.mk x))

theorem EvalMeasurable.integral (h : EvalMeasurable L) (hfin : ∀ x, L x univ ≠ ⊤)
    {F : X × Z → ENNReal} (hf : Measurable F) :
    Measurable (fun x => ∫⁻ z, F (x,z) ∂L x) := by
  have hh := (Measure.measurable_lintegral hf).comp (h.pair hfin)
  simpa only [Function.comp_def,lintegral_map hf measurable_prodMk_left] using hh

theorem EvalMeasurable.joint_integral (h : EvalMeasurable L) (hfin : ∀ x, L x univ ≠ ⊤)
    {F : X × Z → ENNReal} (hf : Measurable F) :
    (∫⁻ p, F p ∂jointLaw ν L) = ∫⁻ x, ∫⁻ z, F (x,z) ∂L x ∂ν := by
  rw [jointLaw,Measure.lintegral_bind (h.pair hfin).aemeasurable hf.aemeasurable]
  simp_rw [lintegral_map hf measurable_prodMk_left]

theorem EvalMeasurable.joint_rect (h : EvalMeasurable L) (hfin : ∀ x, L x univ ≠ ⊤)
    {U : Set X} {C : Set Z} (hU : MeasurableSet U) (hC : MeasurableSet C) :
    jointLaw ν L (U ×ˢ C) = ∫⁻ x in U, L x C ∂ν := by
  rw [jointLaw,Measure.bind_apply (hU.prod hC) (h.pair hfin).aemeasurable,
    ← lintegral_indicator hU]
  apply lintegral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [Measure.map_apply measurable_prodMk_left (hU.prod hC)]
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    congr 1
    ext z
    simp [hx]
  rw [indicator_of_notMem hx]
  have he : Prod.mk x ⁻¹' (U ×ˢ C) = ∅ := by ext z; simp [hx]
  rw [he,measure_empty]

theorem EvalMeasurable.joint_finite [IsFiniteMeasure ν] (h : EvalMeasurable L)
    (hbound : ∀ x, L x univ ≤ 1) : IsFiniteMeasure (jointLaw ν L) := by
  have hfin := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hbound x)
  constructor
  have he := h.joint_rect (ν := ν) hfin MeasurableSet.univ MeasurableSet.univ
  rw [univ_prod_univ,Measure.restrict_univ] at he
  rw [he]
  apply lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) hbound)
  rw [lintegral_const,one_mul]
  exact measure_lt_top _ _

theorem jointLaw_identify [SigmaFinite ν] [CountablyGenerated Z]
    (hL : EvalMeasurable L) (hM : EvalMeasurable M)
    (hl : ∀ x, L x univ ≠ ⊤) (hm : ∀ x, M x univ ≠ ⊤)
    (he : jointLaw ν L = jointLaw ν M) : ∀ᵐ x ∂ν, L x = M x := by
  refine kernel_ae_eq hL hM hl (fun C hC U hU _ => ?_)
  rw [← hL.joint_rect hl hU hC,← hM.joint_rect hm hU hC,he]

variable [TopologicalSpace X] [TopologicalSpace Z] [BorelSpace (X × Z)]
    [HasOuterApproxClosed (X × Z)] [CountablyGenerated Z]

theorem weak_identify_finite [IsFiniteMeasure ν]
    (hL : EvalMeasurable L) (hM : EvalMeasurable M)
    (hl : ∀ x, L x univ ≤ 1) (hm : ∀ x, M x univ ≠ ⊤)
    (ht : ∀ F : BoundedContinuousFunction (X × Z) ℝ≥0,
      (∫⁻ x, ∫⁻ z, (F (x,z) : ENNReal) ∂L x ∂ν) =
      ∫⁻ x, ∫⁻ z, (F (x,z) : ENNReal) ∂M x ∂ν) :
    ∀ᵐ x ∂ν, L x = M x := by
  have hf := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hl x)
  have : IsFiniteMeasure (jointLaw ν L) := hL.joint_finite hl
  apply jointLaw_identify hL hM hf hm
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro F
  have he : Measurable (fun p => (F p : ENNReal)) :=
    (ENNReal.continuous_coe.comp F.continuous).measurable
  rw [hL.joint_integral hf he,hM.joint_integral hm he]
  exact ht F

theorem weak_identify_cutoffs (hL : EvalMeasurable L) (hM : EvalMeasurable M)
    (hl : ∀ x, L x univ ≤ 1) (hm : ∀ x, M x univ ≠ ⊤)
    {W : ℕ → X → ENNReal} (hw : ∀ n, Measurable (W n))
    (hfin : ∀ n, (∫⁻ x, W n x ∂ν) < ⊤) (hcover : ∀ᵐ x ∂ν, ∃ n, W n x ≠ 0)
    (ht : ∀ n, ∀ F : BoundedContinuousFunction (X × Z) ℝ≥0,
      (∫⁻ x, W n x * (∫⁻ z, (F (x,z) : ENNReal) ∂L x) ∂ν) =
      ∫⁻ x, W n x * (∫⁻ z, (F (x,z) : ENNReal) ∂M x) ∂ν) :
    ∀ᵐ x ∂ν, L x = M x := by
  have he (n : ℕ) : ∀ᵐ x ∂ν, W n x ≠ 0 → L x = M x := by
    have : IsFiniteMeasure (ν.withDensity (W n)) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact hfin n
    apply (ae_withDensity_iff (hw n)).mp
    apply weak_identify_finite hL hM hl hm
    intro F
    have hf : Measurable (fun p => (F p : ENNReal)) :=
      (ENNReal.continuous_coe.comp F.continuous).measurable
    have hfin' := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (hl x)
    rw [lintegral_withDensity_eq_lintegral_mul ν (hw n) (hL.integral hfin' hf),
      lintegral_withDensity_eq_lintegral_mul ν (hw n) (hM.integral hm hf)]
    exact ht n F
  filter_upwards [ae_all_iff.mpr he,hcover] with x hx hw'
  obtain ⟨n,hn⟩ := hw'
  exact hx n hn

end Directions.BandGap.Lift
