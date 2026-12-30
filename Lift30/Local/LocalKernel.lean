module

public import Lift30.Local.LocalIdentity

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Identifying conditional measures over a sigma-finite base

Only the target sigma-algebra needs to be countably generated. The
presentation uses measurable evaluations of finite measures throughout.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MeasurableSpace
namespace Directions.BandGap.Lift

section Determining

variable (Z : Type*) [m : MeasurableSpace Z] [CountablyGenerated Z]

def finiteCut (s : Finset ℕ) : Set Z := ⋂ i ∈ (s : Set ℕ), natGeneratingSequence Z i

theorem finiteCut_univ : finiteCut Z ∅ = univ := by
  rw [finiteCut,Finset.coe_empty,biInter_empty]

theorem finiteCut_measurable (s : Finset ℕ) : MeasurableSet (finiteCut Z s) :=
  MeasurableSet.biInter s.countable_toSet (fun n _ => measurableSet_natGeneratingSequence n)

theorem finiteCut_pi : IsPiSystem (range (finiteCut Z)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  exact ⟨s ∪ t,by rw [finiteCut,Finset.coe_union,biInter_union]; rfl⟩

theorem finiteCut_generates : m = generateFrom (range (finiteCut Z)) := by
  apply le_antisymm
  · refine le_trans (generateFrom_natGeneratingSequence Z).symm.le (generateFrom_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨{i},by rw [finiteCut,Finset.coe_singleton,biInter_singleton]⟩
  apply generateFrom_le
  rintro _ ⟨s,rfl⟩
  exact finiteCut_measurable Z s

end Determining

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def EvalMeasurable (K : X → Measure Z) : Prop :=
  ∀ s, MeasurableSet s → Measurable (fun x => K x s)

theorem EvalMeasurable.comp {K : X → Measure Z} {f : Y → X} (h : EvalMeasurable K)
    (hf : Measurable f) : EvalMeasurable (fun y => K (f y)) :=
  fun s hs => (h s hs).comp hf

theorem EvalMeasurable.pair {K : X → Measure Z} (h : EvalMeasurable K)
    (hfin : ∀ x, K x univ ≠ ⊤) :
    Measurable (fun x => (K x).map (Prod.mk x)) := by
  have : ∀ x, IsFiniteMeasure (K x) := fun x => ⟨lt_top_iff_ne_top.mpr (hfin x)⟩
  refine Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    simp_rw [← Measure.dirac_prod,Measure.prod_prod]
    exact ((Measure.measurable_coe hs).comp Measure.measurable_dirac).mul (h _ ht)
  simp_rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ]
  exact h _ MeasurableSet.univ

theorem EvalMeasurable.push {K : X → Measure Z} (h : EvalMeasurable K)
    (hfin : ∀ x, K x univ ≠ ⊤) {D : X → Z → Y}
    (hD : Measurable (fun q : X × Z => D q.1 q.2)) :
    EvalMeasurable (fun x => (K x).map (D x)) := by
  have hmap := (Measure.measurable_map _ hD).comp (h.pair hfin)
  intro s hs
  have hh := (Measure.measurable_coe hs).comp hmap
  simp only [Function.comp_def,Measure.map_map hD measurable_prodMk_left] at hh
  exact hh

theorem kernel_ae_eq [CountablyGenerated Z] {μ : Measure X} [SigmaFinite μ]
    {L M : X → Measure Z} (hL : EvalMeasurable L) (hM : EvalMeasurable M)
    (hfin : ∀ x, L x univ ≠ ⊤)
    (he : ∀ s, MeasurableSet s → ∀ U, MeasurableSet U → μ U < ⊤ →
      ∫⁻ x in U, L x s ∂μ = ∫⁻ x in U, M x s ∂μ) :
    ∀ᵐ x ∂μ, L x = M x := by
  have hh (s : Finset ℕ) : ∀ᵐ x ∂μ, L x (finiteCut Z s) = M x (finiteCut Z s) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hL _ (finiteCut_measurable Z s))
      (hM _ (finiteCut_measurable Z s)) (he _ (finiteCut_measurable Z s))
  filter_upwards [ae_all_iff.mpr hh] with x hx
  refine Measure.ext_of_generateFrom_of_iUnion (range (finiteCut Z)) (fun _ => univ)
    (finiteCut_generates Z) (finiteCut_pi Z) (iUnion_const _)
    (fun _ => ⟨∅,finiteCut_univ Z⟩) (fun _ => hfin x) ?_
  rintro _ ⟨s,rfl⟩
  exact hx s

end Directions.BandGap.Lift
