module

public import Directions.Reduction.BandGapKernelSupport
public import Directions.Reduction.BandGapKernelCompact

/-!
# Vanishing directional losses and an asymptotically tight budget are incompatible
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
variable {P : ℕ → Finset ℂ} {S : Set ℂ} {B : ℝ}
variable {t q ε c : ℕ → ℝ}

theorem discrepancy_limit (B : ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 2)) :
    Tendsto (fun i => discrepancy (t i) (q i) (ε i) B (c i)) atTop (𝓝 0) := by
  have hx := (he.const_sub 1).mul (((hq.pow 2).const_sub 1).mul ((ht.pow 2).const_sub 4))
  have hy := ((hc.const_mul 2).mul ((hc.const_mul 2).sub hx)).sqrt.const_mul 2
  have hz := (((hq.const_mul 6).add (he.const_mul 2)).mul_const B).add (ht.const_mul 2)
  unfold discrepancy
  convert hy.add hz using 2
  norm_num

theorem no_budgets (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (ht₁ : ∀ i, 0 ≤ t i) (hq₁ : ∀ i, 0 ≤ q i) (hq₂ : ∀ i, q i ^ 2 ≤ 1)
    (he₁ : ∀ i, 0 ≤ ε i) (he₂ : ∀ i, ε i ≤ 1)
    (ht₀ : Tendsto t atTop (𝓝 0)) (hq₀ : Tendsto q atTop (𝓝 0))
    (he₀ : Tendsto ε atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 2))
    (h : ∀ i, ∃ V E M, System (P i) V E M (t i) (2*q i) (ε i) ∧
      (∑ d ∈ V, M d) ≤ c i * (P i).card) : False := by
  have hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B :=
    ht.mono fun p h => support_diameter hl hn hdiam (hs p h.1)
  have hB : 0 ≤ B := by
    obtain ⟨p, h⟩ := hb.exists
    exact (norm_nonneg p).trans h
  obtain ⟨hz, hi⟩ := isotropic_limit hl hn
  refine impossible_fits hl hp hb hz hi hs ht hc
    (discrepancy_limit B ht₀ hq₀ he₀ hc) (fun i => ?_)
  obtain ⟨V, E, M, hsys, hM⟩ := h i
  exact kernel_fit (hp i) (hn i) hsys hM (hdiam i) hB (he₁ i) (he₂ i)
    (hq₁ i) (hq₂ i) (ht₁ i)

end BandGap

end Directions
