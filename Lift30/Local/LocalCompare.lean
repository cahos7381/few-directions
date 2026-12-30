module

public import Lift30.Local.LocalJacobian

/-!
# Recovering the conditional law from the equality of the exchange counts

The two sides may initially be described in different coordinates.
The crossing weight is exactly the Jacobian in LocalJacobian.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MeasurableSpace
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {v w : X → ℝ} {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}
    {D : X → Z → Z}

def pairKernel (v w : X → ℝ) (L : ℝ → Measure Z) (D : X → Z → Z)
    (p : (ℝ × ℝ) × X) : Measure Z :=
  (L (pairTime v w p)).map (D p.2)

theorem measurable_pairKernel (hv : Measurable v) (hw : Measurable w)
    (hL : EvalMeasurable L) (hfin : ∀ t, L t univ ≠ ⊤)
    (hD : Measurable (Function.uncurry D)) : EvalMeasurable (pairKernel v w L D) := by
  exact (hL.comp (measurable_pairTime hv hw)).push (fun p => hfin _)
    (D := fun p => D p.2) (hD.comp (measurable_fst.snd.prodMk measurable_snd))

def PairTests (ν : Measure X) (v w : X → ℝ) (L : ℝ → Measure Z)
    (M : ℝ → ℝ → Measure Z) (D : X → Z → Z) : Prop :=
  ∀ C, MeasurableSet C → ∀ U, MeasurableSet U → (rankPlane.prod ν) U < ⊤ →
    (∫⁻ p in U, M p.1.1 p.1.2 C ∂(rankPlane.prod ν)) =
    ∫⁻ p in pairMap v w ⁻¹' U, pairWeight v w p * ((L p.1.2).map (D p.2)) C
      ∂(rankPlane.prod ν)

theorem pair_test_change [SFinite ν] (hv : Measurable v) (hw : Measurable w)
    (hne : ∀ᵐ q ∂ν, v q ≠ w q) (hK : EvalMeasurable (pairKernel v w L D))
    {C : Set Z} (hC : MeasurableSet C)
    {U : Set ((ℝ × ℝ) × X)} (hU : MeasurableSet U) :
    (∫⁻ p in U, pairKernel v w L D p C ∂(rankPlane.prod ν)) =
    ∫⁻ p in pairMap v w ⁻¹' U, pairWeight v w p * ((L p.1.2).map (D p.2)) C
      ∂(rankPlane.prod ν) := by
  rw [← lintegral_indicator hU,← lintegral_indicator (hU.preimage (measurable_pairMap hv hw)),
    pair_change hv hw hne ((hK _ hC).indicator hU)]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hne] with p hp
  by_cases hu : pairMap v w p ∈ U
  · rw [indicator_of_mem hu,indicator_of_mem (mem_preimage.mpr hu)]
    simp only [pairKernel,pairTime,pairMap,crossingTime_initialRanks hp]
  rw [indicator_of_notMem hu,indicator_of_notMem (mt mem_preimage.mp hu),mul_zero]

theorem PairTests.identify [SigmaFinite ν] [CountablyGenerated Z]
    (he : PairTests ν v w L M D) (hv : Measurable v) (hw : Measurable w)
    (hne : ∀ᵐ q ∂ν, v q ≠ w q)
    (hL : EvalMeasurable L) (hfin : ∀ t, L t univ ≠ ⊤)
    (hD : Measurable (Function.uncurry D))
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≠ ⊤) :
    ∀ᵐ p ∂(rankPlane.prod ν), M p.1.1 p.1.2 = pairKernel v w L D p := by
  have hK := measurable_pairKernel hv hw hL hfin hD
  refine kernel_ae_eq (hM.comp measurable_fst) hK (fun p => hm _ _) ?_
  exact fun C hC U hU hu => (he C hC U hU hu).trans (pair_test_change hv hw hne hK hC hU).symm

section Applications

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] {μ : Measure (ℝ × F)}

omit [MetricSpace F] in
theorem AtomlessAxis.unequal [SFinite μ] (h : AtomlessAxis μ) :
    ∀ᵐ q ∂(μ.prod μ), q.1.1 ≠ q.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae (μ := μ) (ν := μ) (p := fun q => q.1.1 ≠ q.2.1)
    (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl).mpr
  exact ae_of_all _ (fun x => (h x.1).mono fun _ hy => hy.symm)

theorem identity_of_pairTests [IsProbabilityMeasure μ] [CountablyGenerated Z]
    {N : Z → ℝ} {d : F → F → Z → Z}
    (hx : AtomlessAxis μ) (hN : Measurable N)
    (hL : EvalMeasurable L) (hb : ∀ t, L t univ ≤ 1)
    (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≠ ⊤)
    (hD : Measurable (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2))
    (hscale : ∀ V W, V ≠ W → ∀ z, N (d V W z) = dist V W*N z)
    (ht : PairTests (μ.prod μ) (fun q => q.1.1) (fun q => q.2.1) L M
      (fun q => d q.1.2 q.2.2)) : PairIdentity μ N d L M := by
  have he := ht.identify measurable_fst.fst measurable_snd.fst hx.unequal hL
    (fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (hb t))
    (hD.comp ((measurable_fst.fst.snd.prodMk measurable_fst.snd.snd).prodMk measurable_snd))
    hM hm
  exact ⟨hN,hL,hb,hlive,fun V W _ => hD.comp (measurable_prodMk_left (x := (V,W))),
    hscale,he.mono fun _ h _ _ => h⟩

end Applications

end Directions.BandGap.Lift
