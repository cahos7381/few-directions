module

public import Directions.Reduction.CanopyTrial

/-!
# Isolating the potential-theoretic statement for the cubic family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}

open Bearing HarmonicView

/-- Logarithmic level condition. Only the measure that generates the
potential is tested. The other geometric and matrix inputs are absent. -/
def Clear (μ : Measure ℂ) : Prop :=
  ∀ (ρ : Measure ℂ), ρ ≤ μ + μ + μ → ∀ v : ℂ, v.im≠0 → ∀ c : ℝ,
    ∀ᵐ y ∂ρ, U ρ v y ≠ c

theorem potential_sum (h : Integrable (fun y => Real.log (Frost.gap v x y)) μ)
    (k : Integrable (fun y => Real.log (Frost.gap v x y)) ν) :
    U (μ+ν) v x = U μ v x + U ν v x :=
  integral_add_measure h k

theorem cubic_level [IsFiniteMeasure μ] (h : Cloud atTop Q Q μ C α B)
    (hc : Clear μ) (hv : v.im≠0) (hν : ν ≤ μ) (c : ℝ) :
    Level μ ν v (cubicField μ Λ v) c := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  let η := μ-ν
  have he : η ≤ μ := Measure.sub_le
  have hs : η+ν=μ := Measure.sub_add_cancel_of_le hν
  have hl : μ+η+η ≤ μ+μ+μ := add_le_add (add_le_add_right he _) he
  have hp : η ≤ μ+η+η := le_add_of_nonneg_left bot_le
  have hi := ae_mono hp (hc _ hl v hv (c+2*Bearing.potential Λ v))
  filter_upwards [hi] with y hy
  have hm := view_log h hv y
  have hk := hm.mono_measure he
  have hu : U η v y + U ν v y = U μ v y := by
    rw [← potential_sum hk (hm.mono_measure hν),hs]
  rw [potential_sum (hm.add_measure hk) hk,potential_sum hm hk] at hy
  unfold barrier cubicField
  change -(2*Bearing.potential Λ v-3*U μ v y+2*U ν v y)≠c
  intro hf
  exact hy (by linarith)

end Canopy

end Directions
