module

public import Directions.Rigidity.Mantle27Proportion
public import Directions.Reduction.FrostPotential

/-!
# Obtaining planar logarithmic bounds from the finite power estimate
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P A : ι → Finset ℂ}
  {μ : Measure ℂ} [IsFiniteMeasure μ] {C α B M : ℝ}
  {σ : Measure ℝ} [IsFiniteMeasure σ] {K H R a : ℝ} {U V : Set ℝ}

theorem cutoff_abs {d : ℝ} (hd : 0 < d) (hb : d ≤ 2*B) :
    ‖Real.log d‖ ≤ Frost.cutoff 1 d + Real.log (max 1 (2*B)) := by
  rw [Real.norm_eq_abs]
  rcases le_total d 1 with h|h
  · rw [abs_of_nonpos (Real.log_nonpos hd.le h),Frost.cutoff,max_eq_left h,Real.log_one,zero_sub]
    exact le_add_of_nonneg_right (Real.log_nonneg (le_max_left _ _))
  rw [abs_of_nonneg (Real.log_nonneg h),Frost.cutoff,max_eq_right h,sub_self,zero_add]
  exact Real.log_le_log hd (hb.trans (le_max_right _ _))

theorem cloud_row (h : Frost.Cloud l P A μ C α B) (p : ℂ) (hp : ‖p‖ ≤ B) :
    Integrable (logDistance id p) μ ∧
      (∫ q, ‖logDistance id p q‖ ∂μ) ≤
        C*(2*1)^α*(1^α/α) + μ.real univ * Real.log (max 1 (2*B)) := by
  let d := fun q : ℂ => ‖p-q‖
  have hd : Measurable d := by unfold d; fun_prop
  have hb := h.small_balls (z := p) (d := d) zero_lt_one
    (fun q => by rw [one_mul,norm_sub_rev])
  have hn := Frost.null_singleton hb h.exponent
  obtain ⟨hi,hu⟩ := Frost.cutoff_control hd hn hb h.exponent zero_lt_one
  let m := Real.log (max 1 (2*B))
  have he : ∀ᵐ q ∂μ, ‖logDistance id p q‖ ≤ Frost.cutoff 1 (d q) + m := by
    filter_upwards [hn,h.compact] with q hq hx
    exact cutoff_abs hq ((norm_sub_le _ _).trans ((add_le_add hp hx).trans_eq (two_mul B).symm))
  have hg := hi.fun_add (integrable_const m)
  have hj : Integrable (logDistance id p) μ :=
    hg.mono' (Real.measurable_log.comp hd).aestronglyMeasurable he
  refine ⟨hj,(integral_mono_ae hj.norm hg he).trans ?_⟩
  rw [integral_add hi (integrable_const m),integral_const,smul_eq_mul]
  exact add_le_add_left hu _

theorem cloud_planeLog (h : Frost.Cloud l P A μ C α B) :
    PlaneLogBound μ (C*(2*1)^α*(1^α/α) + μ.real univ * Real.log (max 1 (2*B))) :=
  h.compact.mono (cloud_row h)

theorem PlaneLogBound.joint (hm : PlaneLogBound μ M) :
    Integrable (Function.uncurry (logDistance id)) (μ.prod μ) := by
  have hk : Measurable (Function.uncurry (logDistance id)) := by
    unfold Function.uncurry logDistance
    fun_prop
  apply (integrable_prod_iff hk.aestronglyMeasurable).mpr
  refine ⟨hm.mono fun _ hx => hx.1,?_⟩
  apply Integrable.of_bound hk.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable M
  filter_upwards [hm] with x hx
  change ‖∫ y, ‖logDistance id x y‖ ∂μ‖ ≤ M
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hx.2

theorem cloud_points (h : Frost.Cloud l P A μ C α B) (hp : 0 < B) : PointLaw μ B := by
  refine ⟨hp,h.compact,?_,(cloud_planeLog h).joint⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  refine ae_of_all _ fun p => ?_
  have hb := h.small_balls (z := p) (d := fun q => ‖q-p‖) zero_lt_one (fun _ => by simp)
  filter_upwards [Frost.null_singleton hb h.exponent] with q hq
  exact (sub_ne_zero.mp (norm_pos_iff.mp hq)).symm

theorem cloud_ordinary_cuts (h : Frost.Cloud l P P μ C α B) (hp : 0 < B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hc : ChartDomain B K H R a U V)
    (ht : DensePencils μ σ H R U a) : OrdinaryCuts μ σ U :=
  ordinary_cuts (cloud_points h hp) (cloud_planeLog h) hv hc ht

end Directions.Mantle
