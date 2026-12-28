module

public import Directions.Reduction.BearingLimit

/-!
# The cubic symbol, its logarithm, and the polynomial matrix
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

def cubic (P : Finset ℂ) (v x : ℂ) := (factor P v)^2 / (jac P v x)^3

def cubicField (μ Λ : Measure ℂ) (v x : ℂ) := 2 * potential Λ v - 3 * U μ v x

theorem cubic_ne (hv : v.im≠0) (P : Finset ℂ) (x : ℂ) :
    cubic P v x≠0 :=
  div_ne_zero (pow_ne_zero _ (factor_ne hv P)) (pow_ne_zero _ (jac_ne hv P x))

theorem cubic_matrix (hp : Regular P) (l : ℕ) (v : ℂ) :
    hankelOn P v (cubic P v) l = Lancet.matrixAt P l (fun _ _ => constant P ^ 2) v := by
  ext i j
  rw [hankelOn,Lancet.matrixAt,Matrix.of_apply,Matrix.of_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [cubic,factor_polynomial hp]
  ring

theorem log_cubic (hv : v.im≠0) (P : Finset ℂ) (x : ℂ) :
    logWeight P (cubic P v) x = 2 * (Real.log ‖factor P v‖ / (P.card:ℝ))
      - 3 * logWeight P (jac P v) x := by
  rw [logWeight,cubic,norm_div,norm_pow,norm_pow,
    Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr (factor_ne hv P)))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (jac_ne hv P x))),
    Real.log_pow,Real.log_pow,logWeight]
  push_cast
  ring

theorem cubic_tracks [IsFiniteMeasure μ] (h : Cloud atTop Q Q μ C α B)
    (hd : DirectionLaw Q Λ) (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tracks atTop Q (fun i => logWeight (Q i) (cubic (Q i) (t i))) (cubicField μ Λ v) := by
  have hu := jac_tracks h ht hv
  have hx := tracks_constant (factor_limit hd.arc ht hv) Q
  have hy := (hx.add hx).sub ((hu.add hu).add hu)
  obtain ⟨T,-,-,hn,ht'⟩ := local_parameter ht hv
  have he : (fun x => potential Λ v + potential Λ v - (U μ v x + U μ v x + U μ v x))
      = cubicField μ Λ v := by funext x;unfold cubicField;ring
  rw [he] at hy
  apply hy.congr
  filter_upwards [ht'] with i hi
  intro x _
  rw [log_cubic (hn _ hi)]
  ring

theorem cubic_continuous [IsFiniteMeasure μ] (h : Cloud atTop Q Q μ C α B)
    (Λ : Measure ℂ) (hv : v.im≠0) : Continuous (cubicField μ Λ v) :=
  continuous_const.sub (continuous_const.mul (h.continuous_at_view hv))

end Bearing

end Directions
