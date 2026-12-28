module

public import Directions.Margin.Sift28Basic

/-!
# Domination of subset limits and inherited exceptional sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

open MeasureTheory Filter Wiring Wiring.Sectors
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {P Q : ℕ → Finset ℂ} {D : ℝ}

/-- A positive-density subset retains domination after passing to a common limit. -/
theorem sub_empirical_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hP : EmpiricalLimit P μ) (hQ : EmpiricalLimit Q ν)
    (hsub : ∀ i, Q i ⊆ P i) (hD : 0 < D) (hcard : ∀ i, ((P i).card : ℝ) ≤ D * (Q i).card) :
    ν ≤ ENNReal.ofReal D • μ := by
  let : IsFiniteMeasure (ENNReal.ofReal D • μ) := ⟨by simp [smul_apply]⟩
  apply tests_dominate
  intro f hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal hD.le, smul_eq_mul]
  apply le_of_tendsto_of_tendsto (real_empirical_limit hQ f hf.1)
    ((real_empirical_limit hP f hf.1).const_mul D)
  refine Eventually.of_forall ?_
  intro i
  dsimp only
  have hsum : (∑ x ∈ Q i, f x) ≤ ∑ x ∈ P i, f x :=
    sum_le_sum_of_subset_of_nonneg (hsub i) (fun x _ _ => (hf.2 x).1)
  have hn : 0 ≤ ∑ x ∈ Q i, f x := sum_nonneg fun x _ => (hf.2 x).1
  by_cases hpos : 0 < (Q i).card
  · have hp := hpos.trans_le (card_le_card (hsub i))
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hcard i) hn,
      mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ D * (Q i).card)]
  · have he := Nat.eq_zero_of_not_pos hpos
    rw [he, Nat.cast_zero, div_zero]
    exact mul_nonneg hD.le (div_nonneg (hn.trans hsum) (by positivity))

theorem sub_absolutely_continuous (h : ν ≤ ENNReal.ofReal D • μ) : ν ≪ μ := by
  intro s hs
  have he := h s
  simpa [smul_apply, hs] using he

theorem sub_no_reconstruction [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν ≤ ENNReal.ofReal D • μ) (ho : NoReconstruction μ) : NoReconstruction ν := by
  intro K hk ha
  have hc := sub_absolutely_continuous h
  exact (hc.prod hc) (ho K hk ha)

theorem sub_line (h : ν ≤ ENNReal.ofReal D • μ) (hl : ∀ p d, μ (rayLine p d) = 0) :
    ∀ p d, ν (rayLine p d) = 0 :=
  fun p d => sub_absolutely_continuous h (hl p d)

theorem sub_diffuse [NullSingletonClass μ] (h : ν ≤ ENNReal.ofReal D • μ) :
    NullSingletonClass ν :=
  ⟨fun z => sub_absolutely_continuous h (measure_singleton z)⟩

end Directions.BandGap.Sift
