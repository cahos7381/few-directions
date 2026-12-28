module

public import Directions.Reduction.Trace27Diffuse

/-!
# Angular differentiation and comparison of transverse secants
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {ν η : Measure ℝ} {s k a c d h u v : ℝ} {X : Set ℝ}

/-- The signed tilt is the angular increment on the positive ray, and its
negative on the negative ray. On both rays v_s = |x| times this tilt. -/
def tilt (s : ℝ) (p : ℝ × ℝ) := intercept s p / |p.1|

def tilted (ρ : Measure (ℝ × ℝ)) (s : ℝ) (X : Set ℝ) :=
  (ρ.restrict (Prod.fst ⁻¹' X)).map (tilt s)

instance finite_tilted [IsFiniteMeasure ρ] (s : ℝ) (X : Set ℝ) :
    IsFiniteMeasure (tilted ρ s X) := by unfold tilted; infer_instance

def TiltData (ρ : Measure (ℝ × ℝ)) (s k : ℝ) (ν : Measure ℝ) : Prop :=
  ∀ X, Horizon X → DensityAt (tilted ρ s X) 0 (k * ν.real X)

theorem segment_mono (hc : 0 ≤ c) (hcd : c ≤ d) (h : ℝ) :
    segmentOf 0 (c*h) ⊆ segmentOf 0 (d*h) := by
  unfold segmentOf
  simp only [zero_add]
  apply Ioc_subset_Ioc
  · rcases le_total 0 h with hn|hn
    · rw [min_eq_left (mul_nonneg hc hn)]
      exact min_le_left _ _
    · exact min_le_min le_rfl (mul_le_mul_of_nonpos_right hcd hn)
  · rcases le_total 0 h with hn|hn
    · exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hcd hn)
    · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc hn)]
      exact le_max_left _ _

theorem segment_scale (ha : 0 < a) (v h : ℝ) :
    v ∈ segmentOf 0 h ↔ v / a ∈ segmentOf 0 (a⁻¹*h) := by
  unfold segmentOf
  simp only [zero_add,inv_mul_eq_div]
  rw [← zero_div a, min_div_div_right ha.le, max_div_div_right ha.le, zero_div]
  exact and_congr (div_lt_div_iff_of_pos_right ha).symm (div_le_div_iff_of_pos_right ha).symm

theorem puncture_scale (ha : 0 < a) :
    Tendsto (fun h : ℝ => a*h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa only [mul_zero] using
      ((show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul a)
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact mul_ne_zero ha.ne' hx

theorem scaled_secant [IsFiniteMeasure η] (hd : DensityAt η 0 k) (ha : 0 ≤ a) :
    Tendsto (fun h => η.real (segmentOf 0 (a*h)) / |h|) (𝓝[≠] 0) (𝓝 (a*k)) := by
  rcases eq_or_lt_of_le ha with he|hp
  · subst a
    simp [segmentOf]
  rw [DensityAt,hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [secant_real] at hd
  apply ((hd.comp (puncture_scale hp)).const_mul a).congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change x ≠ 0 at hx
  simp only [Function.comp_apply,abs_mul,abs_of_pos hp]
  field_simp

theorem tilt_bounds [IsFiniteMeasure ρ] (hc : 0 ≤ c) (hg : ∀ x ∈ X, x ≠ 0)
    (hb : ∀ x ∈ X, c ≤ |x|⁻¹ ∧ |x|⁻¹ ≤ d) (s h : ℝ) :
    (tilted ρ s X).real (segmentOf 0 (c*h)) ≤ (projected ρ s X).real (segmentOf 0 h) ∧
    (projected ρ s X).real (segmentOf 0 h) ≤ (tilted ρ s X).real (segmentOf 0 (d*h)) := by
  have hm : Measurable (tilt s) := by unfold tilt intercept; fun_prop
  have he (u : ℝ) : MeasurableSet (segmentOf 0 u) := measurableSet_Ioc
  unfold tilted projected Measure.real
  rw [Measure.map_apply hm (he _),Measure.map_apply hm (he _),
    Measure.map_apply (intercept_measurable _) (he _),
    Measure.restrict_apply (hm (he _)),Measure.restrict_apply (hm (he _)),
    Measure.restrict_apply (intercept_measurable _ (he _))]
  constructor
  · apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono
    rintro p ⟨hp,hx⟩
    exact ⟨(segment_scale (abs_pos.mpr (hg _ hx)) _ _).mpr
      (segment_mono hc (hb _ hx).1 h hp),hx⟩
  · apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono
    rintro p ⟨hp,hx⟩
    exact ⟨segment_mono (inv_nonneg.mpr (abs_nonneg _)) (hb _ hx).2 h
      ((segment_scale (abs_pos.mpr (hg _ hx)) _ _).mp hp),hx⟩

end Trace
end Directions
