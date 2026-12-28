module

public import Directions.Reduction.Mantle27Edges

/-!
# Vertical differentiation of a normalized direction potential
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Real

/-- A finite slope d represents the unit direction (1,d)/√(1+d²).
The vertical direction contributes zero. -/
def rayLog (s h d : ℝ) := log ‖liftZ (s-d) h‖ - log ‖liftZ (-d) 1‖

def rayPotential (μ : Measure ℝ) (s h : ℝ) := ∫ d, rayLog s h d ∂μ

variable {μ : Measure ℝ} {s d h L : ℝ}

theorem rayLog_measurable (s h : ℝ) : Measurable (rayLog s h) := by
  unfold rayLog liftZ
  fun_prop

theorem unit_height_lb (x : ℝ) : 1 ≤ ‖liftZ x 1‖ := by
  have h := Complex.abs_im_le_norm (liftZ x 1)
  simpa [liftZ] using h

theorem log_triangle {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (h : a ≤ b+c) : log a - log b ≤ log (1+c) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  rw [← log_div ha₀.ne' hb₀.ne']
  apply log_le_log (by positivity)
  rw [div_le_iff₀ hb₀]
  nlinarith

theorem rayLog_unit (s d : ℝ) : |rayLog s 1 d| ≤ log (1+|s|) := by
  have he : liftZ (s-d) 1 - liftZ (-d) 1 = (s:ℂ) := by
    simp only [liftZ,Complex.ofReal_sub,Complex.ofReal_neg]
    ring
  have hh := abs_norm_sub_norm_le (liftZ (s-d) 1) (liftZ (-d) 1)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le] at hh
  rw [rayLog,abs_le,neg_le,neg_sub]
  constructor <;> exact log_triangle (unit_height_lb _) (unit_height_lb _) (abs_nonneg _)
    (by linarith only [hh.1,hh.2])

theorem rayLog_unit_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    Integrable (rayLog s 1) μ := by
  apply (integrable_const (log (1+|s|))).mono' (rayLog_measurable _ _).aestronglyMeasurable
  exact ae_of_all _ (fun d => by rw [Real.norm_eq_abs]; exact rayLog_unit _ _)

theorem rayLog_diff (hd : s-d ≠ 0) (hh : 0 < h) :
    rayLog s h d - rayLog s 0 d = π * h * slopeKernel h (s-d) := by
  have he : ‖liftZ (s-d) 0‖ = |s-d| := by
    rw [show liftZ (s-d) 0 = ((s-d:ℝ):ℂ) by simp [liftZ],Complex.norm_real,Real.norm_eq_abs]
  rw [rayLog,rayLog,sub_sub_sub_cancel_right,he,log_liftZ hd hh]

theorem BoxData.real_log [IsFiniteMeasure μ] (hs : BoxData μ s L) :
    Integrable (rayLog s 0) μ := by
  apply ((rayLog_unit_integrable μ s).sub
    ((hs.kernel_integrable zero_lt_one).const_mul (π*1))).congr
  filter_upwards [hs.no_atom] with d hd
  change rayLog s 1 d - π*1*slopeKernel 1 (s-d) = rayLog s 0 d
  linarith only [rayLog_diff hd zero_lt_one]

theorem BoxData.ray_log [IsFiniteMeasure μ] (hs : BoxData μ s L) (hh : 0 < h) :
    Integrable (rayLog s h) μ := by
  apply (((hs.kernel_integrable hh).const_mul (π*h)).add hs.real_log).congr
  filter_upwards [hs.no_atom] with d hd
  exact (eq_add_of_sub_eq (rayLog_diff hd hh)).symm

theorem BoxData.ray_diff [IsFiniteMeasure μ] (hs : BoxData μ s L) (hh : 0 < h) :
    rayPotential μ s h - rayPotential μ s 0 = π * h * slopeMean μ s h := by
  rw [rayPotential,rayPotential,← integral_sub (hs.ray_log hh) hs.real_log,
    slopeMean,← integral_const_mul]
  exact integral_congr_ae (hs.no_atom.mono fun _ hd => rayLog_diff hd hh)

theorem BoxData.ray_normal [IsFiniteMeasure μ] (hs : BoxData μ s L) :
    Tendsto (fun h => (rayPotential μ s h-rayPotential μ s 0)/(π*h)) (𝓝[>] 0) (𝓝 L) := by
  apply hs.kernel_limit.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [hs.ray_diff hh,mul_div_cancel_left₀ _ (by positivity)]

theorem ray_normal_ae (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ s : ℝ, Integrable (rayLog s 0) μ ∧
      Tendsto (fun h => (rayPotential μ s h-rayPotential μ s 0)/(π*h))
        (𝓝[>] 0) (𝓝 ((μ.rnDeriv volume s).toReal)) :=
  (boxData_ae μ).mono fun _ hs => ⟨hs.real_log,hs.ray_normal⟩

end Directions.Mantle
