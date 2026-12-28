module

public import Directions.Reduction.BandGapKernelCone

/-!
# An elementary local passage from finite tests to pointwise identities on the support
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

/-- Weak convergence of uniformly bounded samples, tested on continuous functions. -/
def EmpiricalLimit (P : ℕ → Finset ℂ) (μ : Measure ℂ) :=
  ∀ f : ℂ → ℂ, Continuous f →
    Tendsto (fun i => empirical (P i) f) atTop (𝓝 (∫ z, f z ∂μ))

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {a b : ℕ → ℂ} {δ : ℕ → ℝ} {A C p : ℂ} {r : ℝ}

theorem cone_limit (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 C))
    (hd : Tendsto δ atTop (𝓝 0)) (hf : ∀ i, Fits (P i) (a i) (b i) (δ i))
    (hs : 0 < μ (Metric.ball p r)) (hr : r ≤ 1) :
    ‖(A * p + C * conj p) - 2 * spinMean μ p‖ ≤ (‖A‖ + ‖C‖ + 6) * r := by
  have hgap : Tendsto (fun i => spinGap (P i) (a i) (b i) p)
      atTop (𝓝 ((A * p + C * conj p) - 2 * spinMean μ p)) :=
    ((ha.mul_const p).add (hb.mul_const (conj p))).sub
      ((hl _ (spin_cont.comp (continuous_const.sub continuous_id))).const_mul 2)
  have hc := (hl (fun z => (cone p r z : ℂ))
    (continuous_ofReal.comp (cone_cont p r))).norm
  have h := le_of_tendsto_of_tendsto' (hgap.norm.mul hc)
    (hd.add ((((ha.norm.add hb.norm).add_const 6).mul_const r).mul hc))
    (fun i => cone_estimate (hp i) (hf i) hr p)
  rw [zero_add] at h
  apply le_of_mul_le_mul_right h
  have he : (∫ z, (cone p r z : ℂ) ∂μ) = ((∫ z, cone p r z ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := cone p r)
  rw [he, Complex.norm_of_nonneg (cone_integral hs hr).le]
  exact cone_integral hs hr

theorem spin_linear (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 C))
    (hd : Tendsto δ atTop (𝓝 0)) (hf : ∀ i, Fits (P i) (a i) (b i) (δ i))
    (hs : ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r)) :
    spinMean μ p = (A/2) * p + (C/2) * conj p + 0 := by
  let D := ‖(A * p + C * conj p) - 2 * spinMean μ p‖
  let L := ‖A‖ + ‖C‖ + 6
  have hn : D = 0 := by
    by_contra h
    have hD : 0 < D := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    have hL : 0 < L := by unfold L; positivity
    have hpos : 0 < min 1 (D/(2*L)) := lt_min zero_lt_one (by positivity)
    have he : D ≤ L * min 1 (D/(2*L)) := cone_limit hl hp ha hb hd hf (hs _ hpos) (min_le_left _ _)
    have h' := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le)
    field_simp at h'
    linarith
  have he := norm_eq_zero.mp hn
  linear_combination -(1/2 : ℂ) * he

end BandGap

end Directions
