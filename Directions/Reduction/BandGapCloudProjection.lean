module

public import Directions.Reduction.BandGapCloudResidual

/-!
# Whitening two orthogonal centered coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {S : Finset ℂ} {p q : ℂ} {c a b : ℝ}

def axisScale (S : Finset ℂ) (f : ℂ → ℝ) := Real.sqrt (S.card / mass S f)

theorem axisScale_pos {f : ℂ → ℝ} (hp : S.Nonempty) (h : 0 < mass S f) :
    0 < axisScale S f := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hp
  exact Real.sqrt_pos_of_pos (by positivity)

theorem axisScale_unit {f : ℂ → ℝ} (h : 0 < mass S f) :
    axisScale S f ^ 2 * mass S f = S.card := by
  rw [axisScale, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']

theorem white_projection {f g : ℂ → ℝ} (hf : 0 < mass S f) (hg : 0 < mass S g)
    (ho : ∑ p ∈ S, f p * g p = 0) (u : ℂ) (hu : ‖u‖ = 1) :
    mass S (fun p => u.re * (axisScale S g * g p) - u.im * (axisScale S f * f p)) = S.card := by
  have he (p : ℂ) : (u.re * (axisScale S g * g p) - u.im * (axisScale S f * f p))^2 =
    u.re^2 * axisScale S g^2 * g p^2 + u.im^2 * axisScale S f^2 * f p^2 -
      (2 * u.re * u.im * axisScale S f * axisScale S g) * (f p * g p) := by ring
  unfold mass
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ho, mul_zero, sub_zero]
  change u.re^2 * axisScale S g^2 * mass S g + u.im^2 * axisScale S f^2 * mass S f = _
  rw [mul_assoc, mul_assoc (u.im^2), axisScale_unit hg, axisScale_unit hf, ← add_mul]
  have hv : u.re^2 + u.im^2 = 1 := by
    rw [sq, sq, ← normSq_apply, normSq_eq_norm_sq, hu, one_pow]
  rw [hv, one_mul]

end BandGap

end Directions
