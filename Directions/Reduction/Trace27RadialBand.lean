module

public import Directions.Reduction.Trace27Tilt

/-!
# Uniform approximation on a bounded interval of reciprocal radii
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {ν : Measure ℝ} {s k c d e : ℝ} {X Y : Set ℝ}

/-- The error parameter multiplies the unweighted mass and is therefore
stable under finite disjoint sums. -/
def ApproxTrace (ρ : Measure (ℝ × ℝ)) (s k : ℝ) (ν : Measure ℝ) (e : ℝ)
    (X : Set ℝ) : Prop :=
  radial k ν X < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[≠] 0,
    |(along ρ s 0 h).real X / |h| - (radial k ν).real X| ≤ e * ν.real X + ε

theorem approx_empty (ρ : Measure (ℝ × ℝ)) (s k : ℝ) (ν : Measure ℝ) (e : ℝ) :
    ApproxTrace ρ s k ν e ∅ := by
  refine ⟨by simp, fun ε he => ?_⟩
  simp [he.le]

theorem ApproxTrace.union [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (hx : ApproxTrace ρ s k ν e X) (hy : ApproxTrace ρ s k ν e Y)
    (hdis : Disjoint X Y) (hm : MeasurableSet Y) : ApproxTrace ρ s k ν e (X ∪ Y) := by
  refine ⟨measure_union_lt_top hx.1 hy.1,fun ε he => ?_⟩
  filter_upwards [hx.2 _ (half_pos he),hy.2 _ (half_pos he)] with h h₁ h₂
  rw [measureReal_union hdis hm, measureReal_union hdis hm hx.1.ne hy.1.ne,
    measureReal_union hdis hm,add_div,mul_add,abs_le]
  rw [abs_le] at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem radial_bounds [IsFiniteMeasure ν] (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : MeasurableSet X) (hb : ∀ x ∈ X, c ≤ |x|⁻¹ ∧ |x|⁻¹ ≤ d) :
    radial k ν X < ⊤ ∧ c * (k * ν.real X) ≤ (radial k ν).real X ∧
    (radial k ν).real X ≤ d * (k * ν.real X) := by
  have hu : radial k ν X ≤ ENNReal.ofReal (k*d) * ν X := by
    rw [radial, withDensity_apply _ hx, ← setLIntegral_const]
    refine setLIntegral_mono' hx (fun x hh => ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hb x hh).2 hk
  have hl : ENNReal.ofReal (k*c) * ν X ≤ radial k ν X := by
    rw [radial, withDensity_apply _ hx, ← setLIntegral_const]
    refine setLIntegral_mono' hx (fun x hh => ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hb x hh).1 hk
  have hf : radial k ν X < ⊤ := hu.trans_lt (by finiteness)
  have hu' := ENNReal.toReal_mono (by finiteness) hu
  have hl' := ENNReal.toReal_mono hf.ne hl
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hk hd)] at hu'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hk hc)] at hl'
  refine ⟨hf,?_,?_⟩
  · unfold Measure.real
    linarith only [hl']
  · unfold Measure.real
    linarith only [hu']

theorem TiltData.approx_band [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (ht : TiltData ρ s k ν) (hk : 0 ≤ k) (hx : Horizon X) (hg : ∀ x ∈ X, x ≠ 0)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hb : ∀ x ∈ X, c ≤ |x|⁻¹ ∧ |x|⁻¹ ≤ c + e) :
    ApproxTrace ρ s k ν (k*e) X := by
  obtain ⟨hf,h₁,h₂⟩ := radial_bounds (ν := ν) hk hc (add_nonneg hc he) hx.meas hb
  refine ⟨hf,fun ε hp => ?_⟩
  have htl := (scaled_secant (ht X hx) hc).eventually
    (eventually_ge_nhds (sub_lt_self _ hp))
  have htu := (scaled_secant (ht X hx) (add_nonneg hc he)).eventually
    (eventually_le_nhds (lt_add_of_pos_right _ hp))
  filter_upwards [htl,htu] with h hl hu
  obtain ⟨ha,hb'⟩ := tilt_bounds (ρ := ρ) hc hg hb s h
  have hw := hl.trans (div_le_div_of_nonneg_right ha (abs_nonneg h))
  have hv := (div_le_div_of_nonneg_right hb' (abs_nonneg h)).trans hu
  rw [along_apply _ _ _ _ hx.meas,abs_le]
  constructor <;> linarith only [h₁,h₂,hw,hv]

end Trace
end Directions
