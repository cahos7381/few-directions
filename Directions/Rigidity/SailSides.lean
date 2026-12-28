module

public import Directions.Rigidity.SailRays

/-!
# The angular charge on one side equals its difference of logarithmic energies
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}


theorem difference (hv : v.im≠0) (hr : x.re ≠ y.re) :
    rayLog v.re |v.im| (rawDirection x y) =
    logDistance (project v) x y - logDistance (project I) x y := by
  have h : (x-y).re ≠ 0 := by rw [sub_re];exact sub_ne_zero.mpr hr
  rw [ray_wrap hv,show rawDirection x y = (x-y).im/(x-y).re by rfl,
    wrap_slope h,Bearing.kernel_delta hv (fun h => hr (congrArg re h))]
  rfl

theorem vertical (v : ℂ) (h : x.re = y.re) :
    logDistance (project v) x y - logDistance (project I) x y = 0 := by
  rw [logDistance,logDistance,← Bearing.project_diff,← Bearing.project_diff]
  simp only [project,sub_re,h,sub_self,ofReal_zero,zero_mul]

variable [IsFiniteMeasure μ]

theorem same_side (hp : PointLaw μ B) (hv : v.im≠0) (hs : MeasurableSet S) :
    rayPotential (slopePair μ S S) v.re |v.im| = Bearing.variation (μ.restrict S) v := by
  have hm : Measurable (Function.uncurry rawDirection) := by
    unfold Function.uncurry rawDirection
    fun_prop
  let Z : Set (ℂ × ℂ) := {p | p.1.re ≠ p.2.re}
  have hk : ∀ w : ℂ, w.im ≠ 0 →
      Integrable (Function.uncurry (logDistance (project w))) ((μ.restrict S).prod (μ.restrict S)) :=
    fun w hw => (hp.nonreal_log hw).mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  rw [rayPotential,slopePair,integral_map hm.aemeasurable
    (rayLog_measurable _ _).aestronglyMeasurable,markedEdges,inter_comm,
    ← Measure.restrict_restrict' (hs.prod hs),← Measure.prod_restrict]
  let k := fun w : ℂ => Function.uncurry (logDistance (project w))
  have hm' : MeasurableSet Z := by
    exact (measurableSet_eq_fun (by fun_prop : Measurable (fun p : ℂ × ℂ => p.1.re))
      (by fun_prop : Measurable (fun p : ℂ × ℂ => p.2.re))).compl
  calc
    _ = ∫ p in Z, k v p - k I p ∂(μ.restrict S).prod (μ.restrict S) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hm'] with p h using difference hv h
    _ = ∫ p, k v p - k I p ∂(μ.restrict S).prod (μ.restrict S) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro p h
        exact vertical v (not_ne_iff.mp h))
    _ = _ := by
      rw [integral_sub (hk _ hv) (hk _ (by simp : I.im≠0)),integral_prod _ (hk _ hv),
        integral_prod _ (hk _ (by simp : I.im≠0))]
      rfl

theorem charge_ray (hp : PointLaw μ B) (hv : v.im≠0)
    (hs : MeasurableSet S) (ht : MeasurableSet T) :
    rayPotential (sameCharge μ S T) v.re |v.im| =
      Bearing.compensation (μ.restrict S) (μ.restrict T) v := by
  rw [Bearing.compensation,← same_side hp hv hs,← same_side hp hv ht,
    sameCharge,rayPotential,integral_smul_nnreal_measure,NNReal.smul_def,
    Real.coe_toNNReal _ (by norm_num),smul_eq_mul,
    integral_add_measure (ray_integrable hv _) (ray_integrable hv _)]
  unfold rayPotential
  ring

open Trace.SampleScreen

theorem all_rays (hp : PointLaw μ B) (h : ArcLimit Q Λ)
    (hn : ∀ᵐ d ∂Λ, d ≠ -1) (hv : v.im≠0)
    (hs : MeasurableSet S) (ht : MeasurableSet T) (hb : 0≤b) :
    rayPotential (pencilCharge μ (chartLaw Λ) b S T) v.re |v.im| =
      b*Bearing.potential Λ v + Bearing.compensation (μ.restrict S) (μ.restrict T) v := by
  have := h.finite
  rw [← law_ray h hn hv,← charge_ray hp hv hs ht,pencilCharge,rayPotential,
    integral_add_measure (ray_integrable hv _) (ray_integrable hv _),
    integral_smul_nnreal_measure,NNReal.smul_def,Real.coe_toNNReal _ hb,smul_eq_mul]
  rfl

end Sail

end Directions
