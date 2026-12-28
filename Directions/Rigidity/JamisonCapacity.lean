module

public import Directions.Rigidity.Mantle27DiscPart
public import Directions.Rigidity.Mantle27DiscCapacity

/-!
# Maximizing probability for logarithmic energy on a compact set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle.Disc Real Metric
open scoped Classical Topology
variable {μ ν ρ : Measure ℂ} [IsFiniteMeasure μ] 
  {B r t R c C e : ℝ} {z w a : ℂ} {F : ℂ → ℂ} {K D : Set ℂ} {u g : ℂ → ℝ}

theorem jamison_optimum (hb : BoundedMass μ)
    (ha : ∀ z, RegularAt μ z) (hc : Continuous (potential μ))
    (hk : IsCompact K) (hm : 0 < μ K) :
    ∃ (ν : Measure ℂ) (e : ℝ), IsProbabilityMeasure ν ∧ Optimum K ν e :=
  choose_optimum hb ha hc hk hm

theorem jamison_capacity_upper (h : Optimum K ν e) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ z ∂ρ, z ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ energy r ρ ρ < e + δ :=
  h.approx hρ hδ

theorem jamison_capacity_limit (h : Optimum K ν e) [IsProbabilityMeasure ν] :
    Tendsto (fun r => energy r ν ν) (𝓝[>] 0) (𝓝 e) :=
  h.energy_limit

theorem jamison_green_energy (h : Equilibrium K ν e) [IsProbabilityMeasure ν] :
    (∫ z, ∫ w, Real.log ‖z-w‖ ∂ν ∂ν) = e :=
  h.energy_eq

end Directions
