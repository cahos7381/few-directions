module

public import Directions.Reduction.Mantle27Ray
public import Directions.Rigidity.Mantle27KernelWeak

/-!
# Local integrability of real normalized direction potentials
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Real

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s L : ℝ} {V : Set ℝ}

theorem rayPotential_measurable (μ : Measure ℝ) [SFinite μ] (h : ℝ) :
    Measurable (fun x => rayPotential μ x h) := by
  have hm : Measurable (Function.uncurry (fun x => rayLog x h)) := by
    unfold Function.uncurry rayLog liftZ
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem rayPotential_unit_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    ‖rayPotential μ s 1‖ ≤ log (1+|s|)*μ.real univ := by
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => by
    rw [Real.norm_eq_abs]
    exact rayLog_unit _ _)

theorem rayPotential_unit_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hv : IsCompact V) : IntegrableOn (fun x => rayPotential μ x 1) V := by
  have hc : Continuous (fun x : ℝ => log (1+|x|)*μ.real univ) := by
    exact ((continuous_const.add continuous_abs).log (fun x => by
      change (1:ℝ)+|x| ≠ 0
      positivity)).mul continuous_const
  exact (hc.continuousOn.integrableOn_compact hv).mono'
    (rayPotential_measurable μ 1).aestronglyMeasurable
    (ae_of_all _ (rayPotential_unit_bound μ))

theorem rayPotential_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hv : IsCompact V) :
    IntegrableOn (fun x => rayPotential μ x 0) V := by
  have h₁ := rayPotential_unit_integrable μ hv
  have h₂ := ((slopeMean_integrable μ zero_lt_one).const_mul (π*1)).integrableOn (s := V)
  apply (h₁.sub' h₂).congr
  filter_upwards [ae_restrict_of_ae (boxData_ae μ)] with x hx
  change rayPotential μ x 1 - π*1*slopeMean μ x 1 = rayPotential μ x 0
  linarith only [hx.ray_diff zero_lt_one]

theorem BoxData.ray_trace (h : BoxData μ s L) :
    Tendsto (rayPotential μ s) (𝓝[>] 0) (𝓝 (rayPotential μ s 0)) := by
  have hp : Tendsto (fun r : ℝ => π*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      ((continuous_const.fun_mul continuous_id : Continuous (fun r : ℝ => π*r)).tendsto 0)
  have ht := (hp.mul h.kernel_limit).add_const (rayPotential μ s 0)
  rw [zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (eq_add_of_sub_eq (h.ray_diff hr)).symm

theorem ray_trace_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ s : ℝ, Tendsto (rayPotential μ s) (𝓝[>] 0) (𝓝 (rayPotential μ s 0)) :=
  (boxData_ae μ).mono fun _ hs => hs.ray_trace

end Directions.Mantle
