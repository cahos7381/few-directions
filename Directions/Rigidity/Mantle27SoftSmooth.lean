module

public import Directions.Rigidity.Mantle27SoftAverage

/-!
# Continuous second derivatives and directional formulas for the soft potential
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.BandGap


open Real Metric
open scoped ComplexConjugate
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {r t : ℝ} {z w a : ℂ} {K : Set ℂ} {σ : ℂ → ℝ}

namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℂ → ℂ × ℝ → E}

theorem average_smooth (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContDiffOn ℝ 2 (Function.uncurry F) (univ ×ˢ domain)) :
    ContDiff ℝ 2 (average ν σ F) := by
  have h₀ := has_average hk hν hc hp (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
  have h₁ := has_average hk hν hc hp (partial_smooth (n := 1) hf)
  have h₂ := continuous_average hk hν hc hp
    (partial_smooth (n := 0) (partial_smooth (n := 1) hf)).continuousOn
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl,contDiff_succ_iff_fderiv]
  refine ⟨fun z => (h₀ z).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ (average ν σ F) = average ν σ (partialMap F) from
      funext fun z => (h₀ z).fderiv,contDiff_one_iff_fderiv]
  refine ⟨fun z => (h₁ z).differentiableAt,?_⟩
  rw [show fderiv ℝ (average ν σ (partialMap F)) = average ν σ (partialMap (partialMap F))
    from funext fun z => (h₁ z).fderiv]
  exact h₂

def along (F : ℂ → ℂ × ℝ → E) (v z : ℂ) (p : ℂ × ℝ) := partialMap F z p v

theorem along_smooth {n : WithTop ℕ∞} (v : ℂ)
    (hf : ContDiffOn ℝ (n+1) (Function.uncurry F) (univ ×ˢ domain)) :
    ContDiffOn ℝ n (Function.uncurry (along F v)) (univ ×ˢ domain) :=
  (partial_smooth hf).clm_apply contDiffOn_const

theorem average_along [CompleteSpace E] (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y)
    (hf : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ domain)) (v z : ℂ) :
    fderiv ℝ (average ν σ F) z v = average ν σ (along F v) z := by
  rw [(has_average hk hν hc hp hf z).fderiv]
  exact ContinuousLinearMap.integral_apply
    (integrable_scale hk hν hc hp (partial_smooth (n := 0) hf).continuousOn z) v

theorem family_one : ContDiffOn ℝ 1 (Function.uncurry family) (univ ×ˢ domain) :=
  family_smooth.of_le (by decide)

end Radial

theorem softPotential_contDiff (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) : ContDiff ℝ 2 (softPotential ν σ) :=
  Radial.average_smooth hk hν hc hp Radial.family_smooth

end Directions.BandGap
