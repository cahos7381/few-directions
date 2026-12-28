module

public import Directions.Reduction.BearingCharge

/-!
# Convergence of the pole correction from the two signed clouds
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def variation (μ : Measure ℂ) (v : ℂ) := energy μ μ v - energy μ μ I

def compensation (μ ν : Measure ℂ) (v : ℂ) :=
  (variation μ v + variation ν v) / 2

theorem moving_energy (h : Cloud atTop Q R μ C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => pairEnergy (Q i).card (R i) (R i) (t i))
      atTop (𝓝 (energy μ μ v)) :=
  ((jac_tracks h ht hv).restrict h.sub).integral h (h.continuous_at_view hv)

theorem moving_variation (h : Cloud atTop Q R μ C α B)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => pairEnergy (Q i).card (R i) (R i) (t i) -
      pairEnergy (Q i).card (R i) (R i) I) atTop (𝓝 (variation μ v)) :=
  (moving_energy h ht hv).sub (h.energy_limit h (by simp))

theorem charge_limit (h : Cloud atTop Q R μ C α B) (g : Cloud atTop Q H ν C α B)
    (hp : ∀ᶠ i in atTop, Regular (R i ∪ H i))
    (ha : ∀ᶠ i in atTop, Disjoint (R i) (H i))
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => Real.log ‖charge (R i ∪ H i) (Spire.signs (R i)) (t i)‖ /
      ((Q i).card:ℝ)^2) atTop (𝓝 (compensation μ ν v)) := by
  obtain ⟨T,-,-,hn,ht'⟩ := local_parameter ht hv
  apply (((moving_variation h ht hv).add (moving_variation g ht hv)).div_const 2).congr'
  filter_upwards [hp,ha,ht'] with i hi hs hg
  exact (charge_pairs hi hs (hn _ hg) _).symm

end Bearing

end Directions
