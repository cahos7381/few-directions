module

public import Directions.Margin.Mantle27TorusRectangle

/-!
# Torsion points on an additive diamond
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {a c d f D : ℂ} {h : ℕ} {S : Finset (ℂ × ℂ)}

/-- A diamond of area two. Coordinates need not be individually injective. -/
theorem diamond_bound (hh : 0 < h)
    (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hArc : Arcs S Prod.fst Prod.snd h)
    (hPQ : ∀ p ∈ S, (a*p.1^2+c)*p.2+(d*p.2^2+f)*p.1 = D*p.1*p.2) :
    S.card ≤ 44 := by
  let J := C (-a)*X^2+C D*X+C (-c)
  have hj : J ≠ 0 := by
    intro hz
    have h₁ := congrArg (eval 0) hz
    simp [J,hc] at h₁
  have hcop : IsCoprime X J := cop_X (neg_ne_zero.mpr hc)
  have hdeg : J.natDegree ≤ 2 := natDegree_quadratic_le
  have hcoef : J.coeff 1 ≠ 0 := by simp [J,coeff_C_mul,hD]
  let F : Fibre := ⟨d,f,X,J,hd,hf,X_ne_zero,hj,hcop,
    by simp,by simp,hdeg,.inr ⟨rfl,hcoef⟩⟩
  let A : Frame := ⟨F,1,1,by simp [F]⟩
  have hp0 : A.R.eval 0 ≠ 0 := by simp [A]
  have hr : A.Rigid := by
    intro s t hs ht hg
    obtain ⟨_,h₂⟩ := Frame.sign_eval hp0 hs ht hg
    change ∀ x, t*J.eval (s*x) = s^1*J.eval x at h₂
    have hts : t = s := by
      have h := h₂ 0
      simp [J] at h
      exact h.resolve_right hc
    subst t
    have hs' : s = 1 := by
      have h := h₂ 1
      rw [pow_one,mul_one] at h
      have h' := mul_left_cancel₀ hs.ne h
      simp only [J,eval_add,eval_mul,eval_X,eval_pow,eval_C,Frame.sq_sign hs,one_pow] at h'
      apply mul_left_cancel₀ hD
      linear_combination h'
    exact ⟨hs',hs'⟩
  have hprice : A.price = 4 := by simp [Frame.price,A]
  have hev : ∀ p ∈ S, A.F.Holds p.1 p.2 := by
    intro p hp
    simp only [A,F,Fibre.Holds,J,eval_mul,eval_add,eval_X,eval_C,eval_pow]
    linear_combination hPQ p hp
  exact (Frame.torsion_bound hh hp0 hr hev hArc).trans (by rw [hprice])

end Directions.Biquad
