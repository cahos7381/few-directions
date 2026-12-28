module

public import Directions.Rigidity.Mantle27SoftTrace

/-!
# Integrated gradient and Laplacian for compactly supported variable smoothing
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

open Radial

theorem softPotential_grad (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    (Wolff.dx (softPotential ν σ) z : ℂ) - Complex.I * (Wolff.dy (softPotential ν σ) z : ℂ) =
      ∫ y, softCauchy (σ y) (z-y) ∂ν := by
  have hv (v : ℂ) := integrable_scale hk hν hc hp
    (along_smooth (n := 0) v family_one).continuousOn z
  unfold Wolff.dx Wolff.dy
  rw [show softPotential ν σ = average ν σ family from rfl,
    average_along hk hν hc hp family_one,average_along hk hν hc hp family_one]
  unfold Radial.average
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul]
  refine (integral_sub ((hv 1).ofReal (𝕜 := ℂ))
    ((hv Complex.I).ofReal.const_mul Complex.I)).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun y => family_grad (hp y) z y)

theorem softPotential_lap (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    Wolff.lap (softPotential ν σ) z = ∫ y, softLap (σ y) (z-y) ∂ν := by
  have hv (v : ℂ) := along_smooth (n := 1) v family_smooth
  have hi (v : ℂ) := integrable_scale hk hν hc hp
    (along_smooth (n := 0) v (hv v)).continuousOn z
  have hx : Wolff.dx (softPotential ν σ) = average ν σ (along family 1) :=
    funext (average_along hk hν hc hp family_one 1)
  have hy : Wolff.dy (softPotential ν σ) = average ν σ (along family Complex.I) :=
    funext (average_along hk hν hc hp family_one Complex.I)
  rw [Wolff.lap,hx,hy,Wolff.dx,Wolff.dy,average_along hk hν hc hp (hv 1),
    average_along hk hν hc hp (hv Complex.I)]
  unfold Radial.average
  rw [← integral_add (hi 1) (hi Complex.I)]
  exact integral_congr_ae (ae_of_all _ fun y => family_lap (hp y) z y)

theorem softLap_nonneg (r : ℝ) (z : ℂ) : 0 ≤ softLap r z :=
  mul_nonneg (by positivity) (le_max_right ..)

theorem softPotential_lap_nonneg (hk : IsCompact K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (hc : Continuous σ) (hp : ∀ y, 0 < σ y) (z : ℂ) :
    0 ≤ Wolff.lap (softPotential ν σ) z := by
  rw [softPotential_lap hk hν hc hp]
  exact integral_nonneg fun _ => softLap_nonneg _ _

end Directions.BandGap
