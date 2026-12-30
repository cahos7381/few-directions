module

public import Lift30.Local.LocalKernel

/-!
# The change of variables from ordered exchanges to initial ranks

The two coordinates are r = z + t v, s = z + t w. Translation in z
followed by a one-dimensional dilation in t gives the factor |w-v|.
We work with nonnegative tests without any integrability restrictions.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

def rankPlane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

instance rankPlane_sigmaFinite : SigmaFinite rankPlane := by
  unfold rankPlane
  infer_instance

def initialRanks (v w : ℝ) (zt : ℝ × ℝ) : ℝ × ℝ :=
  (zt.1+zt.2*v,zt.1+zt.2*w)

def crossingTime (v w : ℝ) (rs : ℝ × ℝ) : ℝ := (rs.2-rs.1)/(w-v)

theorem crossingTime_initialRanks {v w : ℝ} (h : v ≠ w) (p : ℝ × ℝ) :
    crossingTime v w (initialRanks v w p) = p.2 := by
  unfold crossingTime initialRanks
  rw [div_eq_iff (sub_ne_zero.mpr h.symm)]
  ring

theorem scaled_line {a : ℝ} (ha : a ≠ 0) (r : ℝ) {F : ℝ → ENNReal}
    (hf : Measurable F) :
    (∫⁻ t : ℝ, ENNReal.ofReal |a| * F (r+t*a)) = ∫⁻ s : ℝ, F s := by
  let G (s : ℝ) := F (r+s)
  have hg : Measurable G := hf.comp (measurable_id.const_add r)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal |a| * (∫⁻ t : ℝ, G (t*a)) = _
  have hm : Measurable (fun t : ℝ => t*a) := measurable_id.mul_const a
  rw [← lintegral_map hg hm,← smul_eq_mul,
    ← lintegral_smul_measure,Real.smul_map_volume_mul_right ha]
  exact (measurePreserving_add_left volume r).lintegral_comp hf

theorem rank_change {v w : ℝ} (h : v ≠ w) {F : ℝ × ℝ → ENNReal} (hf : Measurable F) :
    (∫⁻ rs, F rs ∂rankPlane) =
    ∫⁻ zt, ENNReal.ofReal |w-v| * F (initialRanks v w zt) ∂rankPlane := by
  let G (r t : ℝ) := ENNReal.ofReal |w-v| * F (r,r+t*(w-v))
  have hg : Measurable (Function.uncurry G) :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.add
      (measurable_snd.mul_const (w-v))))).const_mul _
  have hi : Measurable (initialRanks v w) :=
    (measurable_fst.add (measurable_snd.mul_const v)).prodMk
      (measurable_fst.add (measurable_snd.mul_const w))
  have hG : Measurable (fun zt => ENNReal.ofReal |w-v| * F (initialRanks v w zt)) :=
    (hf.comp hi).const_mul _
  unfold rankPlane
  rw [lintegral_prod F hf.aemeasurable,
    lintegral_prod_symm _ hG.aemeasurable]
  calc
    _ = ∫⁻ r : ℝ, ∫⁻ t : ℝ, G r t := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun r => (scaled_line (sub_ne_zero.mpr h.symm) r
        (hf.comp measurable_prodMk_left)).symm
    _ = ∫⁻ t : ℝ, ∫⁻ r : ℝ, G r t := lintegral_lintegral_swap hg.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      refine ae_of_all _ fun t => ?_
      have hr : Measurable (fun r => G r t) := hg.comp measurable_prodMk_right
      dsimp only
      rw [← (measurePreserving_add_right volume (t*v)).lintegral_comp hr]
      simp only [G,initialRanks]
      congr 1
      funext z
      rw [show z+t*v+t*(w-v) = z+t*w from by ring]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {v w : X → ℝ}

def pairMap (v w : X → ℝ) (z : (ℝ × ℝ) × X) : (ℝ × ℝ) × X :=
  (initialRanks (v z.2) (w z.2) z.1,z.2)

def pairTime (v w : X → ℝ) (z : (ℝ × ℝ) × X) : ℝ := crossingTime (v z.2) (w z.2) z.1

def pairWeight (v w : X → ℝ) (z : (ℝ × ℝ) × X) : ENNReal :=
  ENNReal.ofReal |w z.2-v z.2|

theorem measurable_pairMap (hv : Measurable v) (hw : Measurable w) :
    Measurable (pairMap v w) :=
  ((measurable_fst.fst.add (measurable_fst.snd.mul (hv.comp measurable_snd))).prodMk
    (measurable_fst.fst.add (measurable_fst.snd.mul (hw.comp measurable_snd)))).prodMk
    measurable_snd

theorem measurable_pairTime (hv : Measurable v) (hw : Measurable w) :
    Measurable (pairTime v w) :=
  (measurable_fst.snd.sub measurable_fst.fst).div ((hw.sub hv).comp measurable_snd)

theorem measurable_pairWeight (hv : Measurable v) (hw : Measurable w) :
    Measurable (pairWeight v w) :=
  ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((hw.sub hv).comp measurable_snd))

theorem pair_change [SFinite ν] (hv : Measurable v) (hw : Measurable w)
    (hne : ∀ᵐ q ∂ν, v q ≠ w q) {F : (ℝ × ℝ) × X → ENNReal} (hf : Measurable F) :
    (∫⁻ z, F z ∂(rankPlane.prod ν)) =
    ∫⁻ z, pairWeight v w z * F (pairMap v w z) ∂(rankPlane.prod ν) := by
  have hg : Measurable (fun z => pairWeight v w z * F (pairMap v w z)) :=
    (measurable_pairWeight hv hw).mul (hf.comp (measurable_pairMap hv hw))
  rw [lintegral_prod_symm _ hf.aemeasurable,lintegral_prod_symm _ hg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hne] with q hq
  exact rank_change hq (hf.comp (measurable_prodMk_right (y := q)))

end Directions.BandGap.Lift
