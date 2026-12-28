module

public import Directions.Rotation.Kinetic27Thin

/-!
# Comparison between the moving boundary and a fixed transverse increment
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s h d a c u v : ℝ} {b : ℝ → ℝ}
    {X : Set ℝ}

def vertical (ρ : Measure Plane) (s a : ℝ) (X : Set ℝ) (h : ℝ) :=
  (along ρ s a h).real X / |h|

def diagonal (ρ : Measure Plane) (s : ℝ) (b : ℝ → ℝ) (X : Set ℝ) (h : ℝ) :=
  (weight ρ (s+h) (b (s+h)) X - weight ρ s (b s) X) / h

theorem projected_weight (ρ : Measure Plane) (s a : ℝ) (X : Set ℝ) :
    lineCDF (projected ρ s X) a = weight ρ s a X := by
  rw [lineCDF,projected,map_measureReal_apply (intercept_measurable _) measurableSet_Iic,
    measureReal_restrict_apply (intercept_measurable _ measurableSet_Iic)]
  rfl

theorem vertical_pos (ρ : Measure Plane) (s a : ℝ) (X : Set ℝ) (h : ℝ) :
    0 ≤ vertical ρ s a X h := div_nonneg measureReal_nonneg (abs_nonneg _)

theorem vertical_mono (ρ : Measure Plane) [IsFiniteMeasure ρ] (s a : ℝ) {Y : Set ℝ}
    (hxy : X ⊆ Y) (h : ℝ) : vertical ρ s a X h ≤ vertical ρ s a Y h :=
  div_le_div_of_nonneg_right (measureReal_mono hxy) (abs_nonneg _)

theorem vertical_split (ρ : Measure Plane) [IsFiniteMeasure ρ] (s a : ℝ)
    (hx : MeasurableSet X) (c h : ℝ) :
    vertical ρ s a X h = vertical ρ s a (X ∩ Iic c) h + vertical ρ s a (X ∩ Ioi c) h := by
  simp only [vertical,← add_div,← measureReal_union (μ := along ρ s a h) (mask_partition X c).2
    (hx.inter measurableSet_Ioi),← (mask_partition X c).1]

theorem vertical_secant (hx : MeasurableSet X) :
    vertical ρ s a X h = (weight ρ s (a+h) X - weight ρ s a X)/h := by
  rw [vertical,along_apply _ _ _ _ hx,← secant_real,projected_weight,projected_weight,
    smul_eq_mul,inv_mul_eq_div]

theorem vertical_scaled (hx : MeasurableSet X) :
    u * vertical ρ s a X (u*h) = (weight ρ s (a+u*h) X - weight ρ s a X)/h := by
  rcases eq_or_ne u 0 with hu|hu
  · simp [hu]
  rw [vertical_secant hx, ← mul_div_assoc,mul_div_mul_left _ _ hu]

omit [IsFiniteMeasure ρ] in
theorem diagonal_tendsto (hd : HasDerivAt (fun t => weight ρ t (b t) X) c s) :
    Tendsto (diagonal ρ s b X) (𝓝[≠] 0) (𝓝 c) := by
  unfold diagonal
  simpa only [smul_eq_mul,inv_mul_eq_div] using
    hasDerivAt_iff_tendsto_slope_zero.mp hd


theorem diagonal_bounds (hx : MeasurableSet X) (hh : h ≠ 0)
    (hl : ∀ x ∈ X, u ≤ x + (b (s+h)-b s)/h)
    (hr : ∀ x ∈ X, x + (b (s+h)-b s)/h ≤ v) :
    u * vertical ρ s (b s) X (u*h) ≤ diagonal ρ s b X h ∧
      diagonal ρ s b X h ≤ v * vertical ρ s (b s) X (v*h) := by
  rw [vertical_scaled hx,vertical_scaled hx,diagonal]
  rcases lt_or_gt_of_ne hh with hh|hh
  · constructor
    · apply div_le_div_of_nonpos_of_le hh.le
      refine sub_le_sub (measureReal_mono ?_) le_rfl
      rintro p ⟨hp,hp'⟩
      have hk := (le_div_iff_of_neg hh).mp
        (show u-p.1 ≤ (b (s+h)-b s)/h by linarith only [hl p.1 hp'])
      exact ⟨(below_iff p).mpr (by linarith only [hk,(below_iff p).mp hp]),hp'⟩
    apply div_le_div_of_nonpos_of_le hh.le
    refine sub_le_sub (measureReal_mono ?_) le_rfl
    rintro p ⟨hp,hp'⟩
    have hk := (div_le_iff_of_neg hh).mp
      (show (b (s+h)-b s)/h ≤ v-p.1 by linarith only [hr p.1 hp'])
    exact ⟨(below_iff p).mpr (by linarith only [hk,(below_iff p).mp hp]),hp'⟩
  constructor
  · apply div_le_div_of_nonneg_right _ hh.le
    refine sub_le_sub (measureReal_mono ?_) le_rfl
    rintro p ⟨hp,hp'⟩
    have hk := (le_div_iff₀ hh).mp
      (show u-p.1 ≤ (b (s+h)-b s)/h by linarith only [hl p.1 hp'])
    exact ⟨(below_iff p).mpr (by linarith only [hk,(below_iff p).mp hp]),hp'⟩
  apply div_le_div_of_nonneg_right _ hh.le
  refine sub_le_sub (measureReal_mono ?_) le_rfl
  rintro p ⟨hp,hp'⟩
  have hk := (div_le_iff₀ hh).mp
    (show (b (s+h)-b s)/h ≤ v-p.1 by linarith only [hr p.1 hp'])
  exact ⟨(below_iff p).mpr (by linarith only [hk,(below_iff p).mp hp]),hp'⟩

end Directions.Kinetic
