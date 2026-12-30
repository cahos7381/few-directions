module

public import Lift30.Local.LocalWeak

/-!
# From the weak comparison in the two original coordinate systems
to the conditional pair identity

The tests are products of a cutoff in the initial ranks and particle
marks with one arbitrary bounded nonnegative continuous function of
all variables. The crossing tests use the pushforward of these tests.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MeasurableSpace
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {v w : X → ℝ} {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z}
    {D : X → Z → Z}

theorem pairKernel_mass (hL : ∀ t, L t univ ≤ 1)
    (hD : Measurable (Function.uncurry D)) (p : (ℝ × ℝ) × X) :
    pairKernel v w L D p univ ≠ ⊤ := by
  have hd : Measurable (D p.2) := hD.comp measurable_prodMk_left
  rw [pairKernel,Measure.map_apply hd MeasurableSet.univ,preimage_univ]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hL _)

theorem pair_change_integral [SFinite ν] (hv : Measurable v) (hw : Measurable w)
    (hne : ∀ᵐ q ∂ν, v q ≠ w q)
    (hL : EvalMeasurable L) (hbound : ∀ t, L t univ ≤ 1)
    (hD : Measurable (Function.uncurry D))
    {W : (ℝ × ℝ) × X → ENNReal} (hW : Measurable W)
    {F : ((ℝ × ℝ) × X) × Z → ENNReal} (hF : Measurable F) :
    (∫⁻ p, W p * (∫⁻ z, F (p,z) ∂pairKernel v w L D p) ∂(rankPlane.prod ν)) =
    ∫⁻ p, pairWeight v w p * (W (pairMap v w p) *
      (∫⁻ z, F (pairMap v w p,D p.2 z) ∂L p.1.2)) ∂(rankPlane.prod ν) := by
  have hfin := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (hbound t)
  have hK := measurable_pairKernel hv hw hL hfin hD
  have hh : Measurable (fun p => W p * (∫⁻ z, F (p,z) ∂pairKernel v w L D p)) :=
    hW.mul (hK.integral (pairKernel_mass hbound hD) hF)
  rw [pair_change hv hw hne hh]
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hne] with p hp
  have he : pairKernel v w L D (pairMap v w p) = (L p.1.2).map (D p.2) := by
    simp only [pairKernel,pairTime,pairMap,crossingTime_initialRanks hp]
  have hd : Measurable (D p.2) := hD.comp measurable_prodMk_left
  have hf : Measurable (fun z => F (pairMap v w p,z)) := hF.comp measurable_prodMk_left
  rw [he,lintegral_map hf hd]

section Weak

variable [TopologicalSpace X] [TopologicalSpace Z]
    [BorelSpace (((ℝ × ℝ) × X) × Z)]
    [HasOuterApproxClosed (((ℝ × ℝ) × X) × Z)] [CountablyGenerated Z]

def WeakPairTests (ν : Measure X) (v w : X → ℝ) (L : ℝ → Measure Z)
    (M : ℝ → ℝ → Measure Z) (D : X → Z → Z)
    (W : ℕ → (ℝ × ℝ) × X → ENNReal) : Prop :=
  ∀ n, ∀ F : BoundedContinuousFunction (((ℝ × ℝ) × X) × Z) ℝ≥0,
    (∫⁻ p, W n p * (∫⁻ z, (F (p,z) : ENNReal) ∂M p.1.1 p.1.2) ∂(rankPlane.prod ν)) =
    ∫⁻ p, pairWeight v w p * (W n (pairMap v w p) *
      (∫⁻ z, (F (pairMap v w p,D p.2 z) : ENNReal) ∂L p.1.2)) ∂(rankPlane.prod ν)

theorem WeakPairTests.identify [SFinite ν]
    {W : ℕ → (ℝ × ℝ) × X → ENNReal} (ht : WeakPairTests ν v w L M D W)
    (hv : Measurable v) (hw : Measurable w) (hne : ∀ᵐ q ∂ν, v q ≠ w q)
    (hL : EvalMeasurable L) (hl : ∀ t, L t univ ≤ 1)
    (hD : Measurable (Function.uncurry D))
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hW : ∀ n, Measurable (W n))
    (hfin : ∀ n, (∫⁻ p, W n p ∂(rankPlane.prod ν)) < ⊤)
    (hcover : ∀ᵐ p ∂(rankPlane.prod ν), ∃ n, W n p ≠ 0) :
    ∀ᵐ p ∂(rankPlane.prod ν), M p.1.1 p.1.2 = pairKernel v w L D p := by
  have hf := fun t => ne_top_of_le_ne_top ENNReal.one_ne_top (hl t)
  have hK := measurable_pairKernel hv hw hL hf hD
  refine weak_identify_cutoffs (hM.comp measurable_fst) hK (fun p => hm _ _)
    (pairKernel_mass hl hD) hW hfin hcover (fun n F => ?_)
  have he : Measurable (fun q => (F q : ENNReal)) :=
    (ENNReal.continuous_coe.comp F.continuous).measurable
  exact (ht n F).trans (pair_change_integral hv hw hne hL hl hD (hW n) he).symm

end Weak

section Applications

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    {μ : Measure (ℝ × F)}

theorem identity_of_weakTests [IsProbabilityMeasure μ]
    {N : Z → ℝ} {d : F → F → Z → Z} {W : ℕ → (ℝ × ℝ) × ((ℝ × F) × ℝ × F) → ENNReal}
    (hx : AtomlessAxis μ) (hN : Measurable N)
    (hL : EvalMeasurable L) (hb : ∀ t, L t univ ≤ 1)
    (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hD : Measurable (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2))
    (hscale : ∀ V W, V ≠ W → ∀ z, N (d V W z) = dist V W*N z)
    (hW : ∀ n, Measurable (W n))
    (hfin : ∀ n, (∫⁻ p, W n p ∂(rankPlane.prod (μ.prod μ))) < ⊤)
    (hcover : ∀ᵐ p ∂(rankPlane.prod (μ.prod μ)), ∃ n, W n p ≠ 0)
    (ht : WeakPairTests (μ.prod μ) (fun q => q.1.1) (fun q => q.2.1) L M
      (fun q => d q.1.2 q.2.2) W) : PairIdentity μ N d L M := by
  have he := ht.identify measurable_fst.fst measurable_snd.fst hx.unequal hL hb
    (hD.comp ((measurable_fst.fst.snd.prodMk measurable_fst.snd.snd).prodMk measurable_snd))
    hM hm hW hfin hcover
  exact ⟨hN,hL,hb,hlive,fun V W _ => hD.comp (measurable_prodMk_left (x := (V,W))),
    hscale,he.mono fun _ h _ _ => h⟩

end Applications

end Directions.BandGap.Lift
