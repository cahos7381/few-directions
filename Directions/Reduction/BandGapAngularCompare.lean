module

public import Directions.Reduction.BandGapAngularCluster

/-!
# Comparison of cutoff observer tests with the limiting direction measure
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {Q : ℕ → Finset ℂ} {μ ν Λ : Measure ℂ} {C α : ℝ}
variable {P : Finset ℂ} {p q d : ℂ} {f : ℂ → ℝ} {φ : ℕ → ℕ}

theorem fade_compare [IsFiniteMeasure μ] {B : ℝ}
    (h : Frost.Cloud atTop Q Q μ C α B)
    (hg : ∀ i, General (Q i)) (hl : DirectionLimit Q Λ)
    (hp : Accumulates Q p) (hf : UnitTest f) (n : ℕ) :
    (∫ q, sightTest f n p q ∂μ) ≤ ∫ d, f d ∂Λ := by
  by_contra! hlt
  let I := fun z => ∫ q, sightTest f n z q ∂μ
  let J := ∫ d, f d ∂Λ
  let ε := (I p - J)/4
  change J < I p at hlt
  have he : 0 < ε := by unfold ε; linarith
  have hi : Continuous I := integral_sight_cont hf n
  obtain ⟨r,hr,hcont⟩ := Metric.continuousAt_iff.mp (hi.continuousAt (x:=p)) ε he
  have hu := h.uniform (isCompact_closedBall p r) (sight_cont hf n) he
  have hd := (hl f hf.1).eventually_lt_const (show J < J+ε by linarith)
  obtain ⟨i,⟨z,hz,hz'⟩,hi,hj⟩ := ((hp r hr).and_eventually (hu.and hd)).exists
  have h₁ := hcont hz'
  rw [Real.dist_eq] at h₁
  have h₂ := hi z (Metric.mem_closedBall.mpr hz'.le)
  change |Frost.average _ _ _ - I z| < ε at h₂
  have h₃ := fan_sum (hg i) hz hf n
  have heq : 4 * ε = I p - J := by unfold ε; ring
  linarith [(abs_lt.mp h₁).1, (abs_lt.mp h₂).1]

end BandGap

end Directions
