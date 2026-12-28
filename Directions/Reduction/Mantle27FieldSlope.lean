module

public import Directions.Reduction.Mantle27Vertical

/-!
# External fields have no first-order vertical contribution
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex
open scoped ComplexConjugate
variable {F : ℂ → ℂ} {R B s ε : ℝ}

theorem project_vertical (x : ℂ) (s h : ℝ) :
    project (liftZ s h) x = liftZ (x.re*s-x.im) (x.re*h) := by
  simp only [project,liftZ,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem project_horizontal (x : ℂ) (s : ℝ) :
    project s x = ((x.re*s-x.im:ℝ) : ℂ) := by simp [project]

theorem field_slope_near
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hR : B*|s| + B < R) (he : 0 < ε) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ x : ℂ, ‖x‖ ≤ B →
      |(F (project (liftZ s h) x)).re - (F (project s x)).re| ≤ ε * B * |h| := by
  have hn := normal_increment_uniform hf hs hR he
  have h₀ : ∀ᶠ h in 𝓝 (0:ℝ), ∀ a ∈ Icc (-B) B, ∀ b : ℝ, |b| ≤ B*|s| + B →
      |(F (liftZ b (a*h))).re - (F b).re| ≤ ε * |a*h| := by
    apply compact_eventually (p := fun p : ℝ × ℝ => ∀ b : ℝ, |b| ≤ B*|s| + B →
      |(F (liftZ b (p.1*p.2))).re - (F b).re| ≤ ε * |p.1*p.2|) isCompact_Icc
    intro a _
    have ht : Tendsto (fun p : ℝ × ℝ => p.1*p.2) (𝓝 (a,0)) (𝓝 0) := by
      simpa using (continuous_fst.fun_mul continuous_snd : Continuous
        (fun p : ℝ × ℝ => p.1*p.2)).tendsto (a,0)
    exact ht.eventually hn
  filter_upwards [h₀] with h hh x hx
  rw [project_vertical,project_horizontal]
  have ha := (Complex.abs_re_le_norm x).trans hx
  have hb : |x.re*s-x.im| ≤ B*|s| + B := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      ((Complex.abs_im_le_norm x).trans hx)
  apply (hh _ (abs_le.mp ha) _ hb).trans
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha he.le) (abs_nonneg _)

def fieldSlope (F : ℂ → ℂ) (s h : ℝ) (x : ℂ) :=
  ((F (project (liftZ s h) x)).re - (F (project s x)).re) / h

theorem fieldSlope_uniform
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hR : B*|s| + B < R) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ x : ℂ, ‖x‖ ≤ B → |fieldSlope F s h x| ≤ ε := by
  filter_upwards [field_slope_near hf hs hR (div_pos he hB)] with h hh x hx
  by_cases hz : h = 0
  · simp [fieldSlope,hz,he.le]
  rw [fieldSlope,abs_div,div_le_iff₀ (abs_pos.mpr hz)]
  simpa only [div_mul_cancel₀ _ hB.ne'] using hh x hx

/-- Uniformity permits the density itself to vary with height. -/
theorem fieldSlope_integral {μ : Measure ℂ} [IsFiniteMeasure μ] {w : ℝ → ℂ → ℝ}
    (hf : DifferentiableOn ℂ F (Metric.ball 0 R))
    (hs : ∀ z : ℂ, ‖z‖ < R → F (conj z) = conj (F z))
    (hR : B*|s| + B < R) (hB : 0 < B) (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ B)
    (hw : ∀ h, ∀ᵐ x ∂μ, |w h x| ≤ 1) :
    Tendsto (fun h => ∫ x, w h x * fieldSlope F s h x ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd : 0 < μ.real univ + 1 := by positivity
  have hp := div_pos he hd
  filter_upwards [fieldSlope_uniform hf hs hR hB hp] with h hh
  rw [dist_zero_right]
  have hu : ∀ᵐ x ∂μ, ‖w h x * fieldSlope F s h x‖ ≤ ε / (μ.real univ + 1) := by
    filter_upwards [hw h,hb] with x hx hb'
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (hh _ hb')
  apply (norm_integral_le_of_norm_le_const hu).trans_lt
  exact (mul_lt_mul_of_pos_left (lt_add_one (μ.real univ)) hp).trans_eq
    (div_mul_cancel₀ _ hd.ne')

end Directions.Mantle
