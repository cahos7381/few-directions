module

public import Directions.Reduction.BandGapRadiusMass

/-!
# A transverse observer from the normalized covariance
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

theorem shift_variance (hn : Isotropic P) (hu : ‖u‖ = 1) (q : ℂ) :
    (P.card:ℝ) ≤ ∑ z ∈ P, (det u z - det u q)^2 := by
  have hm := (hn u hu).2
  change ∑ z ∈ P, (det u z)^2 = (P.card:ℝ) at hm
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc]
  rw [hm, ← mul_sum, ← sum_mul, (hn u hu).1, sum_const, nsmul_eq_mul]
  simp only [zero_mul, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (by positivity)

/-- A second observer sees a transverse displacement comparable to its distance
from the central sample. This uses the covariance in the transverse direction. -/
theorem transverse_witness (hn : Isotropic P) (hp : P.Nonempty) (hu : ‖u‖ = 1)
    (q : ℂ) : ∃ z ∈ P, ‖z‖ + 5 < 8 * |det u z - det u q| := by
  by_contra! h
  have hi : 64 * ∑ z ∈ P, (det u z - det u q)^2 ≤
      ∑ z ∈ P, (2*‖z‖^2 + 50) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro z hz
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr (h z hz)
    rw [mul_pow, sq_abs] at hsq
    nlinarith [sq_nonneg (‖z‖ - 5)]
  rw [sum_add_distrib, ← mul_sum, total_norm_square hn, sum_const, nsmul_eq_mul] at hi
  have hpos : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  linarith [shift_variance hn hu q]

end BandGap

end Directions
