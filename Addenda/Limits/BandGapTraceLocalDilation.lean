module

public import Addenda.Limits.BandGapTraceFieldNull

/-!
# A similarity preserving the principal value and the linear density
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric Wolff
open scoped Topology ENNReal

variable {μ : Measure ℂ} {p z w x y c : ℂ} {r t d R M A δ ε : ℝ}
    {K E S T : Set ℂ} {f : ℂ → ℂ}

variable {b g : ℂ → ℝ} {B : ℝ}

variable {C H : ℝ}

variable {u v : ℂ → ℝ} {D L : ℝ} {h : ℂ → ℂ}

variable {a : ℂ} {ρ : ℝ}


/-- Rescale space and mass by the same factor, preserving the Cauchy transform. -/
def traceZoom (a : ℂ) (ρ : ℝ) (z : ℂ) : ℂ := (z-a) / (ρ:ℂ)

def tracePush (μ : Measure ℂ) (a : ℂ) (ρ : ℝ) :=
  (ENNReal.ofReal ρ⁻¹) • μ.map (traceZoom a ρ)

theorem trace_zoom_cont (a : ℂ) (ρ : ℝ) : Continuous (traceZoom a ρ) := by
  unfold traceZoom
  fun_prop

theorem trace_push_finite (μ : Measure ℂ) [IsFiniteMeasure μ] (a : ℂ) (ρ : ℝ) :
    IsFiniteMeasure (tracePush μ a ρ) := by
  constructor
  rw [tracePush,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem trace_zoom_inv (a z : ℂ) (hρ : 0 < ρ) : a + ρ * traceZoom a ρ z = z := by
  have hn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [traceZoom,mul_div_cancel₀ _ hn,add_sub_cancel]

theorem trace_zoom_norm (a p w : ℂ) (hρ : 0 < ρ) :
    ‖traceZoom a ρ p - traceZoom a ρ w‖ = ‖p-w‖ / ρ := by
  rw [traceZoom,traceZoom,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hρ]

theorem trace_zoom_preimage (a p : ℂ) (hρ : 0 < ρ) (r : ℝ) :
    traceZoom a ρ ⁻¹' closedBall (traceZoom a ρ p) r = closedBall p (ρ*r) := by
  ext w
  rw [Set.mem_preimage,mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm,
    trace_zoom_norm a w p hρ,div_le_iff₀ hρ,mul_comm ρ]

theorem trace_push_mass (μ : Measure ℂ) (a p : ℂ) (hρ : 0 < ρ) (r : ℝ) :
    (tracePush μ a ρ).real (closedBall (traceZoom a ρ p) r) =
      ρ⁻¹ * μ.real (closedBall p (ρ*r)) := by
  rw [measureReal_def,tracePush,smul_apply,smul_eq_mul,
    Measure.map_apply (trace_zoom_cont a ρ).measurable measurableSet_closedBall,
    trace_zoom_preimage a p hρ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem trace_push_preimage_null (μ : Measure ℂ) (a : ℂ) (hρ : 0 < ρ)
    (hs : MeasurableSet S) (hm : tracePush μ a ρ S = 0) : μ (traceZoom a ρ ⁻¹' S) = 0 := by
  rw [tracePush,smul_apply,smul_eq_mul,
    Measure.map_apply (trace_zoom_cont a ρ).measurable hs] at hm
  exact (mul_eq_zero.mp hm).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end BandGap

end Directions
