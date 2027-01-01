/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Torus.ExpandInput
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Expand
open Real
variable {A B : Finset ℂ} {H : AddSubgroup ℂ} {r e : ℕ}
variable {ι : Type*} {v : ι → ℂ} {x t u : ℂ}

theorem small_root (w : ℂ) (s : ℕ) (hw : ‖w‖ = 1) (hs : 0 < s) :
    ∃ z : ℂ, z^s = w ∧ ‖z‖ = 1 ∧ ‖z-1‖ ≤ 4/s := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let z := Complex.exp (Complex.I * ((w.arg/s:ℝ):ℂ))
  refine ⟨z,?_,?_,?_⟩
  · have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    unfold z
    rw [←Complex.exp_natCast_mul]
    refine Eq.trans ?_ h
    congr 1
    push_cast
    field_simp
  · unfold z
    rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_div, show |(s:ℝ)| = (s:ℝ) from abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right ((Complex.abs_arg_le_pi w).trans pi_le_four)
      (by positivity)

theorem shape (w : ℂ) (s : ℕ) (hw : ‖w‖ = 1) (hs : 0 < s) :
    ∃ z : ℂ, z^s = w ∧ ‖z-1‖ ≤ 4/s := by
  obtain ⟨z,hz,_,hd⟩ := small_root w s hw hs
  exact ⟨z,hz,hd⟩

theorem root_near (w b : ℂ) (s : ℕ) (hw : ‖w‖ = 1) (hb : ‖b‖ = 1) (hs : 0 < s) :
    ∃ z : ℂ, z^s = w ∧ ‖z‖ = 1 ∧ ‖z-b‖ ≤ 4/s := by
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  obtain ⟨z,hz,hu,hd⟩ := small_root (w/b^s) s (by rw [norm_div,norm_pow,hw,hb]; simp) hs
  refine ⟨z*b,?_,by rw [norm_mul,hu,hb,mul_one],?_⟩
  · rw [mul_pow,hz,div_mul_cancel₀ _ (pow_ne_zero _ hb₀)]
  rw [show z*b-b = (z-1)*b by ring,norm_mul,hb,mul_one]
  exact hd

end Expand

end ComplexGap


end Directions.Critical
