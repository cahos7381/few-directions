module

public import Directions.Reduction.BandGapKernelLimit

/-!
# Compactness of the two coefficients excludes vanishing discrepancy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {a b : ℕ → ℂ} {δ : ℕ → ℝ} {A C p : ℂ} {r : ℝ}

variable {c : ℕ → ℝ}

theorem bounded_pair (hc : Tendsto c atTop (𝓝 2))
    (ha : ∀ i, ‖a i‖ ≤ c i) (hb : ∀ i, ‖b i‖ ≤ c i) :
    ∃ A C : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 A) ∧ Tendsto (b ∘ φ) atTop (𝓝 C) := by
  have hk := isCompact_closedBall (0 : ℂ) 3
  have hmem : ∀ᶠ i in atTop, (a i, b i) ∈ Metric.closedBall (0 : ℂ) 3 ×ˢ
      Metric.closedBall (0 : ℂ) 3 := by
    filter_upwards [hc.eventually_lt_const (show (2:ℝ) < 3 by norm_num)] with i hi
    simpa only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right] using
      And.intro ((ha i).trans hi.le) ((hb i).trans hi.le)
  obtain ⟨x, _, φ, hm, hφ⟩ := (hk.prod hk).tendsto_subseq'
    (x := fun i => (a i, b i)) hmem.frequently
  rw [nhds_prod_eq] at hφ
  exact ⟨x.1, x.2, φ, hm, hφ.fst, hφ.snd⟩

variable [NullSingletonClass μ] {S : Set ℂ} {R : ℝ}

theorem impossible_fits (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hR : ∀ᵐ z ∂μ, ‖z‖ ≤ R) (hz : (∫ z, z ∂μ) = 0)
    (hi : (∫ z, z ^ 2 ∂μ) = 0)
    (hs : ∀ p ∈ S, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r))
    (ht : ∀ᵐ p ∂μ, p ∈ S ∧ TwoLimits S p)
    (hc : Tendsto c atTop (𝓝 2)) (hd : Tendsto δ atTop (𝓝 0))
    (hf : ∀ i, ∃ A C : ℂ, ‖A‖ ≤ c i ∧ ‖C‖ ≤ c i ∧ Fits (P i) A C (δ i)) : False := by
  choose a b ha hb hfit using hf
  obtain ⟨A, C, φ, hm, hx, hy⟩ := bounded_pair hc ha hb
  have hl' : EmpiricalLimit (P ∘ φ) μ := fun f h => (hl f h).comp hm.tendsto_atTop
  refine no_linear_spin (A := A/2) (B := C/2) (C := 0) hR hz hi hs ht ?_
  exact fun z h => spin_linear hl' (fun i => hp (φ i)) hx hy
    (hd.comp hm.tendsto_atTop) (fun i => hfit (φ i)) (hs z h)

end BandGap

end Directions
