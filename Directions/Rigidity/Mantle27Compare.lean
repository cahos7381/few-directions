module

public import Directions.Rigidity.Mantle27Sight

/-!
# Comparison of the edge and interval kernels at a good slope
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


variable {μ : Measure ℂ} [IsFiniteMeasure μ] {S T : Set ℂ} {p q : ℂ}
  {s h L : ℝ} {σ : Measure ℝ} [IsFiniteMeasure σ] {F : ℝ → ℝ}

def boxEdge (s h : ℝ) := eyeKernel (fun d => boxKernel h (s-d))

theorem edgeKernel_eye (s h : ℝ) :
    edgeKernel s h = eyeKernel (fun d => slopeKernel h (s-d)) := by
  ext p q
  by_cases hp : p.re = q.re
  · simp [edgeKernel,eyeKernel,hp]
  simp [edgeKernel,eyeKernel,hp,slope_fraction hp,rawDirection]

theorem slopeKernel_test (s h : ℝ) : Measurable (fun d => slopeKernel h (s-d)) := by
  unfold slopeKernel
  fun_prop

theorem boxKernel_test (s h : ℝ) : Measurable (fun d => boxKernel h (s-d)) := by
  unfold boxKernel
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const

omit [IsFiniteMeasure μ] in
theorem edgeKernel_value (s h : ℝ) (hS : MeasurableSet S) (p : ℂ) :
    potential μ (edgeKernel s h) (mark S) p = slopeMean (seen μ S p) s h := by
  rw [edgeKernel_eye]
  exact eyeKernel_seen (slopeKernel_test _ _) hS _

theorem boxEdge_value (s h : ℝ) (hS : MeasurableSet S) (p : ℂ) :
    potential μ (boxEdge s h) (mark S) p = boxMean (seen μ S p) s h := by
  rw [boxEdge,eyeKernel_seen (boxKernel_test _ _) hS _,boxMean_integral]

theorem BoxData.slope_upper {C : ℝ} (hs : BoxData σ s L)
    (hc : ∀ r, 0 < r → boxMean σ s r ≤ C) (hh : 0 < h) :
    slopeMean σ s h ≤ C := by
  rw [hs.kernel_mean hh]
  have hi := (radiusDensity_integrable.mul_const C).mono'
    (radius_mean_measurable _ _ _).aestronglyMeasurable (radius_bound hc hh)
  have hu : (∫ r, radiusDensity r * C ∂radii) = C := by
    rw [integral_mul_const,radiusDensity_integral,one_mul]
  apply le_trans _ hu.le
  apply integral_mono_ae hi (radiusDensity_integrable.mul_const C)
  filter_upwards [radius_ae] with r hr
  exact mul_le_mul_of_nonneg_left (hc _ (mul_pos hh hr)) (radiusDensity_nonneg _)

omit [IsFiniteMeasure μ] in
theorem BoxData.rowBounds (hs : BoxData σ s L) (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      RowBound μ (edgeKernel s h) C ∧ RowBound μ (boxEdge s h) C := by
  obtain ⟨C,hc⟩ := hs.bound
  have hp : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max C 1,fun h hh => ?_⟩
  rw [edgeKernel_eye]
  exact ⟨eyeKernel_rowBound hv hp (slopeKernel_test s h) (fun _ => slopeKernel_nonneg hh _)
    (hs.kernel_integrable hh) ((hs.slope_upper hc hh).trans (le_max_left _ _)),
    eyeKernel_rowBound hv hp (boxKernel_test s h) (fun _ => boxKernel_nonneg _ _)
      (boxMean_integrable _ _) ((boxMean_integral _ _).trans_le ((hc h hh).trans (le_max_left _ _)))⟩

end Directions.Mantle
