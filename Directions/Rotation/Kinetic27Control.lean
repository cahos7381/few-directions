module

public import Directions.Rotation.Kinetic27Clock

/-!
# Scalar functions controlled by CDF increments
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

/-- A scalar function varying at most C times as fast as the cumulative
distribution of σ. No strictly positive lower bound on the clock is imposed. -/
structure Controlled (σ : Measure ℝ) (C : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ s t : ℝ, s ≤ t → |f t - f s| ≤ C * (lineCDF σ t - lineCDF σ s)

variable {σ : Measure ℝ} {C s d l : ℝ} {f : ℝ → ℝ}

theorem Controlled.abs (h : Controlled σ C f) (s t : ℝ) :
    |f s - f t| ≤ C * |lineCDF σ s - lineCDF σ t| := by
  rcases le_total t s with ht | ht
  · exact (h.bound t s ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.nonneg)
  rw [abs_sub_comm,abs_sub_comm (lineCDF σ s)]
  exact (h.bound s t ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.nonneg)

theorem Controlled.neg (h : Controlled σ C f) : Controlled σ C (fun x => -f x) := by
  refine ⟨h.nonneg,fun s t hst => ?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.bound _ _ hst

theorem Controlled.monotone (h : Controlled σ C f) :
    Monotone (fun x => C*lineCDF σ x + f x) := by
  intro s t hst
  linarith only [(abs_sub_le_iff.mp (h.bound s t hst)).2]

theorem Controlled.deriv_bound (h : Controlled σ C f) (hs : DensityAt σ s l)
    (hd : HasDerivAt f d s) : |d| ≤ C*l := by
  have h₁ : 0 ≤ C*l+d := ((hs.const_mul C).add hd).deriv ▸ h.monotone.deriv_nonneg
  have h₂ : 0 ≤ C*l+ -d := ((hs.const_mul C).add hd.neg).deriv ▸ h.neg.monotone.deriv_nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [IsFiniteMeasure σ]

theorem Controlled.bdd (h : Controlled σ C f) (x : ℝ) :
    |f x| ≤ |f 0| + C*mass σ := by
  have hu : |lineCDF σ x - lineCDF σ 0| ≤ mass σ := by
    obtain ⟨hx,hx'⟩ := lineCDF_bounds σ x
    obtain ⟨hz,hz'⟩ := lineCDF_bounds σ 0
    rw [abs_sub_le_iff]; constructor <;> linarith
  have he := (h.abs x 0).trans (mul_le_mul_of_nonneg_left hu h.nonneg)
  linarith only [he, abs_sub_abs_le_abs_sub (f x) (f 0)]

theorem Controlled.continuous (h : Controlled σ C f) (ha : σ ≪ volume) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := (Metric.continuousAt_iff (a := x)).mp (cdf_continuous ha).continuousAt
    _ (show 0 < ε/(C+1) from div_pos he (by linarith only [h.nonneg]))
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have h₁ := hu hy
  rw [Real.dist_eq,lt_div_iff₀ (by linarith only [h.nonneg] : 0 < C+1)] at h₁
  rw [Real.dist_eq]
  linarith only [h.abs y x,h₁,abs_nonneg (lineCDF σ y - lineCDF σ x)]

theorem Controlled.positive_lift (h : Controlled σ C f) (ha : σ ≪ volume) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ s t : ℝ, s ≤ t →
      μ.real (Ioc s t) = (C*lineCDF σ t+f t) - (C*lineCDF σ s+f s) := by
  have hc := ((cdf_continuous ha).const_mul C).add (h.continuous ha)
  refine stieltjes_exists (B := C*mass σ + (|f 0|+C*mass σ)) h.monotone hc ?_
  intro x
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg h.nonneg (lineCDF_bounds σ x).1)]
  exact add_le_add (mul_le_mul_of_nonneg_left (lineCDF_bounds σ x).2 h.nonneg) (h.bdd x)

theorem Controlled.lift (h : Controlled σ C f) (ha : σ ≪ volume) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ ≪ volume ∧ ∀ s t : ℝ, s ≤ t →
      μ.real (Ioc s t) = (C*lineCDF σ t+f t) - (C*lineCDF σ s+f s) := by
  obtain ⟨μ,hμ,hp⟩ := h.positive_lift ha
  obtain ⟨ν,hν,hn⟩ := h.neg.positive_lift ha
  let k : NNReal := ⟨2*C,mul_nonneg (by norm_num) h.nonneg⟩
  have he : μ+ν = k • σ := by
    apply Measure.ext_of_Ioc
    intro s t hst
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    change (μ+ν).real (Ioc s t) = (k • σ).real (Ioc s t)
    rw [measureReal_add_apply,measureReal_nnreal_smul_apply,hp s t hst.le,hn s t hst.le,
      lineCDF_Ioc hst.le,show (k:ℝ) = 2*C from rfl]
    ring
  have hl : μ ≤ k • σ := by rw [← he]; exact Measure.le_add_right le_rfl
  exact ⟨μ,hμ,(Measure.absolutelyContinuous_of_le hl).trans (ha.smul_left k),hp⟩

end Directions.Kinetic
