module

public import Lift30.Local.LocalGridLimit
/-!
# Reordering the weak limits in the rank and cell coordinates
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} {v w : X → ℝ} {K : ℝ × ℝ → Measure Z}

def swapIntensity (ν : Measure X) (v w : X → ℝ) : Measure X :=
  ν.withDensity (fun x => ENNReal.ofReal |w x-v x|)

theorem swapIntensity_finite [IsFiniteMeasure ν] {C : ℝ}
    (hb : ∀ᵐ x ∂ν, |w x-v x| ≤ C) : IsFiniteMeasure (swapIntensity ν v w) := by
  constructor
  rw [swapIntensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C)
    (hb.mono fun _ h => ENNReal.ofReal_le_ofReal h))
  rw [lintegral_const]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)

theorem rank_grid_integral [SFinite ν]
    (hK : EvalMeasurable K) (hk : ∀ r, K r univ ≠ ⊤)
    {G : ((ℝ × ℝ) × X) × Z → ENNReal} (hg : Measurable G) :
    (∫⁻ r, ∫⁻ z, ∫⁻ x, G ((r,x),z) ∂ν ∂K r ∂rankPlane) =
    ∫⁻ p, ∫⁻ z, G (p,z) ∂K p.1 ∂(rankPlane.prod ν) := by
  have hm := (hK.comp (measurable_fst (β := X))).integral (fun p => hk p.1) hg
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr_ae
  refine ae_of_all _ fun r => ?_
  have : IsFiniteMeasure (K r) := ⟨lt_top_iff_ne_top.mpr (hk r)⟩
  have he : Measurable (fun p : Z × X => G ((r,p.2),p.1)) :=
    hg.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact lintegral_lintegral_swap (f := fun z x => G ((r,x),z)) he.aemeasurable

theorem swap_grid_integral [SFinite ν] [SFinite (swapIntensity ν v w)]
    (hv : Measurable v) (hw : Measurable w)
    (hK : EvalMeasurable K) (hk : ∀ r, K r univ ≠ ⊤)
    {G : ((ℝ × ℝ) × X) × Z → ENNReal} (hg : Measurable G) :
    (∫⁻ r, ∫⁻ z, ∫⁻ x, G ((r,x),z) ∂swapIntensity ν v w ∂K r ∂rankPlane) =
    ∫⁻ p, pairWeight v w p * (∫⁻ z, G (p,z) ∂K p.1) ∂(rankPlane.prod ν) := by
  have hm := (hK.comp (measurable_fst (β := X))).integral (fun p => hk p.1) hg
  rw [rank_grid_integral hK hk hg,lintegral_prod _ hm.aemeasurable,
    lintegral_prod (fun p => pairWeight v w p * (∫⁻ z, G (p,z) ∂K p.1))
      ((measurable_pairWeight hv hw).mul hm).aemeasurable]
  apply lintegral_congr_ae
  refine ae_of_all _ fun r => ?_
  have hd : Measurable (fun x => ENNReal.ofReal |w x-v x|) :=
    (continuous_abs.measurable.comp (hw.sub hv)).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul ν hd (hm.comp (measurable_prodMk_left (x := r)))

def unpackTest (G : RankTest X Z) (p : ((ℝ × ℝ) × Z) × X) : ℝ :=
  G ((p.1.1,p.2),p.1.2)

variable [MetricSpace X] [MetricSpace Z] {G : RankTest X Z}

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem continuous_unpackTest (hg : Continuous G) : Continuous (unpackTest G) :=
  NNReal.continuous_coe.comp
    (hg.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd))

omit [MeasurableSpace X] [MeasurableSpace Z] in
theorem compact_unpackTest (hk : HasCompactSupport G) : HasCompactSupport (unpackTest G) := by
  have hc : IsCompact (tsupport G) := hk
  let f (p : ((ℝ × ℝ) × X) × Z) := ((p.1.1,p.2),p.1.2)
  have hf : Continuous f := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  apply HasCompactSupport.of_support_subset_isCompact (hc.image hf)
  intro p hp
  refine ⟨((p.1.1,p.2),p.1.2),subset_tsupport G ?_,rfl⟩
  intro h
  exact hp (by rw [unpackTest,h,NNReal.coe_zero])

end Directions.BandGap.Lift
