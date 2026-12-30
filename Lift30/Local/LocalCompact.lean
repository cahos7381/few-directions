module

public import Lift30.Local.LocalCutoff

/-!
# Compact, continuous, off-diagonal comparison suffices for equation (11)

The left and right sides in CompactPairTests are in their original
rank and crossing coordinates. There is no assumed pointwise identity
of kernels and no tail assumption on the second horizontal coordinate.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MetricSpace X] [MetricSpace Z] {ν : Measure X} {v w : X → ℝ}
    {L : ℝ → Measure Z} {M : ℝ → ℝ → Measure Z} {D : X → Z → Z}
    {f : (ℝ × ℝ) × X → ℝ}

def CompactPairTests (ν : Measure X) (v w : X → ℝ) (L : ℝ → Measure Z)
    (M : ℝ → ℝ → Measure Z) (D : X → Z → Z) (f : (ℝ × ℝ) × X → ℝ) : Prop :=
  ∀ G : ((ℝ × ℝ) × X) × Z → ℝ≥0, Continuous G → HasCompactSupport G →
    (∀ p ∈ tsupport G, 0 < f p.1) →
    (∫⁻ p, (∫⁻ z, (G (p,z) : ENNReal) ∂M p.1.1 p.1.2) ∂(rankPlane.prod ν)) =
    ∫⁻ p, pairWeight v w p *
      (∫⁻ z, (G (pairMap v w p,D p.2 z) : ENNReal) ∂L p.1.2) ∂(rankPlane.prod ν)

theorem CompactPairTests.weak [ProperSpace X] [CompactSpace Z]
    (h : CompactPairTests ν v w L M D f) (hf : Continuous f) (o : (ℝ × ℝ) × X) :
    WeakPairTests ν v w L M D (fun n p => (clip f o n p : ENNReal)) := by
  intro n F
  have hh := h (fun p => clip f o n p.1*F p)
    (((clip_continuous hf o n).comp continuous_fst).mul F.continuous)
    (clip_product_compact o n) (clip_product_positive hf o n)
  simp only [ENNReal.coe_mul] at hh
  simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hh
  exact hh

instance rankPlane_locallyFinite : IsLocallyFiniteMeasure rankPlane := by
  unfold rankPlane
  infer_instance

section Applications

variable {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [ProperSpace F]
    [BorelSpace Z] [CompactSpace Z] {μ : Measure (ℝ × F)}

def offDiagonal (p : (ℝ × ℝ) × ((ℝ × F) × ℝ × F)) : ℝ :=
  dist p.2.1.1 p.2.2.1 * dist p.2.1.2 p.2.2.2

omit [MeasurableSpace F] [BorelSpace F] [ProperSpace F] in
theorem offDiagonal_continuous : Continuous (offDiagonal (F := F)) :=
  (continuous_snd.fst.fst.dist continuous_snd.snd.fst).mul
    (continuous_snd.fst.snd.dist continuous_snd.snd.snd)

theorem offDiagonal_ae [SFinite μ] (hx : AtomlessAxis μ)
    (hy : ∀ y : F, ∀ᵐ q ∂μ, q.2 ≠ y) :
    ∀ᵐ p ∂(rankPlane.prod (μ.prod μ)), 0 < offDiagonal p := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hx.unequal,
    Measure.quasiMeasurePreserving_snd.ae (ae_unequal_second hy)] with p hp hq
  exact mul_pos (dist_pos.mpr hp) (dist_pos.mpr hq)

theorem identity_of_compactTests [IsProbabilityMeasure μ]
    {N : Z → ℝ} {d : F → F → Z → Z}
    (hx : AtomlessAxis μ) (hy : ∀ y : F, ∀ᵐ q ∂μ, q.2 ≠ y) (hN : Measurable N)
    (hL : EvalMeasurable L) (hb : ∀ t, L t univ ≤ 1)
    (hlive : ¬∀ᵐ t : ℝ, L t {z | 0 < N z} = 0)
    (hM : EvalMeasurable (Function.uncurry M)) (hm : ∀ r s, M r s univ ≤ 1)
    (hD : Measurable (fun q : (F × F) × Z => d q.1.1 q.1.2 q.2))
    (hscale : ∀ V W, V ≠ W → ∀ z, N (d V W z) = dist V W*N z)
    (ht : CompactPairTests (μ.prod μ) (fun q => q.1.1) (fun q => q.2.1) L M
      (fun q => d q.1.2 q.2.2) offDiagonal) : PairIdentity μ N d L M := by
  obtain ⟨q,_⟩ := (ae_of_all μ (fun _ => trivial)).exists
  let o := (((0,0) : ℝ × ℝ),q,q)
  have hf := offDiagonal_continuous (F := F)
  exact identity_of_weakTests hx hN hL hb hlive hM hm hD hscale
    (fun n => (ENNReal.continuous_coe.comp (clip_continuous hf o n)).measurable)
    (clip_finite hf o) ((offDiagonal_ae hx hy).mono (fun _ hp => clip_cover o hp))
    (ht.weak hf o)

end Applications

end Directions.BandGap.Lift
