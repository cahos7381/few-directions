module

public import Directions.Margin.Mantle27TorusBound

/-!
# Detecting sign symmetries by evaluation
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

theorem sq_sign {s : ℂ} (hs : Sign s) : s^2 = 1 := by
  rcases hs with rfl|rfl <;> norm_num

theorem sign_eval {s t : ℂ} (h₀ : A.R.eval 0 ≠ 0) (hs : Sign s) (ht : Sign t)
    (ha : A.Agrees (A.base.scale A.r s t)) :
    (∀ x, A.R.eval (s*x) = A.R.eval x) ∧
    ∀ x, t*A.F.J.eval (s*x) = s^A.r*A.F.J.eval x := by
  obtain ⟨z,_,hu,hv,_⟩ := ha
  have h₁ (x : ℂ) : s^A.r*(A.F.d*A.R.eval (s*x)) = z*A.R.eval x := by
    have h := congrArg (eval x) hu
    simpa only [base,Probe.scale,eval_mul,eval_C,eval_comp,eval_X,sq_sign ht,mul_one] using h
  have hz : s^A.r*A.F.d = z := by
    apply mul_right_cancel₀ h₀
    simpa only [mul_zero,mul_assoc] using h₁ 0
  constructor
  · intro x
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero A.r hs.ne) A.F.hd)
    rw [mul_assoc,h₁,hz]
  intro x
  have h := congrArg (eval x) hv
  simp only [base,Probe.scale,eval_mul,eval_C,eval_comp,eval_X,eval_neg,← hz] at h
  apply mul_left_cancel₀ A.F.hd
  linear_combination -h

end Frame
end Directions.Biquad
