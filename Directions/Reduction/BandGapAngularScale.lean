module

public import Directions.Reduction.BandGapAngularCompact

/-!
# The direction measure has mass equal to the asymptotic direction ratio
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

structure DirectionLaw (Q : ℕ → Finset ℂ) (Λ : Measure ℂ) : Prop where
  finite : IsFiniteMeasure Λ
  unit : ∀ᵐ d ∂Λ, ‖d‖ = 1
  mass : Λ.real Set.univ ≤ 3/2
  ratio : Tendsto (fun i => directionRatio (Q i)) atTop (𝓝 (Λ.real Set.univ))
  weak : DirectionLimit Q Λ

theorem weighted_test (hs : (codes P).Nonempty) (f : ℂ → ℝ) :
    directionRatio P * ((∑ d ∈ codes P, f d) / (codes P).card) =
      Frost.average P.card (codes P) f := by
  have h : ((codes P).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [directionRatio, Frost.average]
  field_simp

theorem scale_limit [IsProbabilityMeasure μ] {c : ℝ}
    (hp : ∀ i, (codes (Q i)).Nonempty)
    (hl : EmpiricalLimit (fun i => codes (Q i)) μ)
    (hr : Tendsto (fun i => directionRatio (Q i)) atTop (𝓝 c))
    (hc : c ∈ Set.Icc (0:ℝ) (3/2)) :
    DirectionLaw Q (ENNReal.ofReal c • μ) := by
  have hm : (ENNReal.ofReal c • μ).real Set.univ = c := by
    rw [Measure.real, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hc.1]
  refine ⟨⟨?_⟩,?_,by rw [hm]; exact hc.2, by rw [hm]; exact hr,?_⟩
  · rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  · rw [ae_iff, _root_.smul_apply, smul_eq_mul, ae_iff.mp (code_support hp hl), mul_zero]
  intro f hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.1, smul_eq_mul]
  exact (hr.mul (real_empirical_limit hl f hf)).congr'
    (Eventually.of_forall fun i => weighted_test (hp i) f)

end BandGap

end Directions
