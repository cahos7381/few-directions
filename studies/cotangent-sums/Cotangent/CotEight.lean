/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotThird

/-!
# Distinct mixed endpoints are separated by the third residue
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a₀ b₀ c₀ d₁ e₀ v₀ w₀ s₀ t₀ : κ}

set_option maxHeartbeats 900000 in
theorem third_eight (hs : s₀^3+s₀+1=0)
    (he : theta s₀ b₀=0 ∨ theta s₀ (b₀+1)=0) :
    third s₀ b₀=(s₀^2+s₀)*(b₀^2+b₀)+s₀^2+1 := by
  unfold theta at he
  unfold third
  rcases he with h|h <;> grind (ringSteps := 500000)

theorem third_exclusion (hs : s₀≠0) (hs' : s₀+1≠0)
    (ht : t₀=0 ∨ t₀+s₀+1=0)
    (ha : a₀≠0) (ha' : a₀≠1) (hb : b₀≠0) (hb' : b₀≠1)
    (he : quartic s₀ a₀=(s₀+1)*t₀) (hf : quartic s₀ b₀=(s₀+1)*t₀)
    (hu : twiced s₀ a₀=mirror s₀ t₀)
    (hv : third s₀ a₀=third s₀ b₀) : a₀=b₀ := by
  have h₁ := forced_eight hs hs' he ha ha' ht hu
  have h₂ := third_eight h₁ ((zero_either he ha ha' ht).imp And.right And.right)
  have h₃ := third_eight h₁ ((zero_either hf hb hb' ht).imp And.right And.right)
  have hk : s₀^2+s₀≠0 := by rw [show s₀^2+s₀=s₀*(s₀+1) by ring];exact mul_ne_zero hs hs'
  rw [h₂,h₃] at hv
  have hm := mul_left_cancel₀ hk (add_right_cancel (add_right_cancel hv))
  by_contra h
  have hn : a₀+b₀+1=0 := by
    apply (mul_eq_zero.mp (show (a₀-b₀)*_=0 from ?_)).resolve_left (sub_ne_zero.mpr h)
    linear_combination hm
  have hp := quartic_pair h (he.trans hf.symm)
  exact (pow_ne_zero 2 hs') (by grind)

end Witt

end Cotangent
