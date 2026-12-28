module

public import Directions.Rigidity.Mantle27DiscRegular

/-!
# Uniform lower trace at an arbitrary compact carrier via a nearest point
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


namespace Disc

open Real Metric
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

open BandGap

def edgeError (a z w : ℂ) := log (1 + min 1 (‖z-a‖ / ‖z-w‖))

theorem edge_meas (a z : ℂ) : Measurable (edgeError a z) := by
  unfold edgeError
  fun_prop

theorem edge_bound (a z w : ℂ) : ‖edgeError a z w‖ ≤ log 2 := by
  have hn : 0 ≤ min 1 (‖z-a‖ / ‖z-w‖) := by positivity
  have hh := le_add_of_nonneg_right (a := (1:ℝ)) hn
  rw [edgeError,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hh)]
  exact log_le_log (zero_lt_one.trans_le hh) (by linarith only [min_le_left 1 (‖z-a‖ / ‖z-w‖)])

theorem edge_int (ν : Measure ℂ) [IsFiniteMeasure ν] (a z : ℂ) :
    Integrable (edgeError a z) ν :=
  Integrable.of_bound (edge_meas a z).aestronglyMeasurable (log 2)
    (ae_of_all _ (edge_bound a z))

theorem edge_tendsto (ha : RegularAt ν a) :
    Tendsto (fun z => ∫ w, edgeError a z w ∂ν) (𝓝 a) (𝓝 0) := by
  rw [← integral_zero ℂ ℝ (μ := ν)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => log 2)
    (Eventually.of_forall fun z => (edge_meas a z).aestronglyMeasurable)
    (Eventually.of_forall fun z => ae_of_all _ (edge_bound a z))
    (integrable_const _) ?_
  filter_upwards [ha.2] with w hw
  have ht : ContinuousAt (fun z => edgeError a z w) a := by
    unfold edgeError
    have hh := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)
    exact (continuousAt_const.add (continuousAt_const.min
      ((continuousAt_id.sub continuousAt_const).norm.div
        (continuousAt_id.sub continuousAt_const).norm hh))).log (by simp)
  simpa [ContinuousAt,edgeError] using ht

theorem edge_compare {x : ℂ} (ha : ‖z-x‖ ≤ ‖z-a‖)
    (hw : ‖z-x‖ ≤ ‖z-w‖) (hn : z ≠ w) (hx : x ≠ w) :
    kernel x w - kernel z w ≤ edgeError a z w := by
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [kernel,kernel,← log_div hp.ne' hz.ne']
  apply log_le_log (div_pos hp hz)
  have hh : ‖x-w‖ ≤ ‖z-w‖ + ‖z-x‖ := by
    rw [add_comm,norm_sub_rev z x]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hm : ‖z-x‖ / ‖z-w‖ ≤ min 1 (‖z-a‖ / ‖z-w‖) :=
    le_min (div_le_one_of_le₀ hw hz.le) (div_le_div_of_nonneg_right ha hz.le)
  apply le_trans _ (add_le_add le_rfl hm)
  rw [← div_self hz.ne',← add_div]
  exact div_le_div_of_nonneg_right hh hz.le

end Disc

end Directions.Mantle
