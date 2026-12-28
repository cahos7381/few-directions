module

public import Directions.Reduction.LancetHankel
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Exterior control from the maximum principle for a reversed polynomial
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Lancet

open scoped Classical Matrix
open Wiring Jet Polynomial Plex
variable {P S A B : Finset ℂ} {x y t z : ℂ} {d : ℝ} {m n l k r : ℕ}

open Metric
variable {F : ℂ[X]} {R M : ℝ}

theorem reverse_identity (hd : F.natDegree ≤ n) (hz : z ≠ 0) :
    ‖(reflect n F).eval z⁻¹‖ * ‖z‖^n = ‖F.eval z‖ := by
  let := invertibleOfNonzero hz
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z n F hd
  rw [invOf_eq_inv,eval₂_id, eval₂_id] at h
  rw [← norm_pow, ← norm_mul,h]

theorem exterior (hd : F.natDegree ≤ n) (hr : 0 < R)
    (hm : ∀ w : ℂ, ‖w‖ = R → ‖F.eval w‖ ≤ M) (hz : R ≤ ‖z‖) :
    ‖F.eval z‖ ≤ M*(‖z‖/R)^n := by
  have hz₀ : 0 < ‖z‖ := hr.trans_le hz
  have hu : R⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have h : ‖(reflect n F).eval z⁻¹‖ ≤ M/R^n := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le
      (U:=ball (0:ℂ) R⁻¹) isBounded_ball (reflect n F).differentiable.diffContOnCl
    · intro w hw
      rw [frontier_ball _ hu,mem_sphere,dist_zero_right] at hw
      have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp (hw ▸ hu)
      have he : ‖w⁻¹‖ = R := by rw [norm_inv,hw,inv_inv]
      have he' := reverse_identity hd (inv_ne_zero hw₀)
      rw [inv_inv,he] at he'
      exact (le_div_iff₀ (pow_pos hr _)).mpr (he'.trans_le (hm _ he))
    · rw [closure_ball _ hu,mem_closedBall,dist_zero_right,norm_inv]
      exact (inv_le_inv₀ hz₀ hr).mpr hz
  rw [← reverse_identity hd (norm_pos_iff.mp hz₀),div_pow]
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg z) n)).trans_eq
  ring

theorem disk_bound (hd : F.natDegree ≤ n) (hr : 0 < R)
    (hm : ∀ w : ℂ, ‖w-t‖ ≤ R → ‖F.eval w‖ ≤ M) (z : ℂ) :
    ‖F.eval z‖ ≤ M*(max 1 (‖z-t‖/R))^n := by
  rcases le_total ‖z-t‖ R with hl|hg
  · rw [max_eq_left ((div_le_one hr).mpr hl),one_pow,mul_one]
    exact hm _ hl
  rw [max_eq_right ((one_le_div hr).mpr hg)]
  let G := F.comp (X+C t)
  have hh : G.natDegree ≤ n := by
    unfold G
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hd
  have hu : ∀ w : ℂ, ‖w‖ = R → ‖G.eval w‖ ≤ M := by
    intro w hw
    unfold G
    rw [eval_comp,eval_add,eval_X,eval_C]
    exact hm _ (by simpa using hw.le)
  have hs := exterior hh hr hu hg
  simpa only [G,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel] using hs

end Lancet

end Directions
