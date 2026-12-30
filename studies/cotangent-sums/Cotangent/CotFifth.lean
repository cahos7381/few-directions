/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotSeparate

/-!
# The remaining residue pattern is forced into the field of eight elements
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

def theta (s b : κ) := b^3+s*b+s*(s+1)

theorem zero_either (h : quartic s₀ b₀=(s₀+1)*t₀) (hb : b₀≠0) (hb' : b₀≠1)
    (he : t₀=0 ∨ t₀+s₀+1=0) :
    (t₀=0 ∧ theta s₀ b₀=0) ∨ (t₀=s₀+1 ∧ theta s₀ (b₀+1)=0) := by
  unfold quartic at h
  rcases he with ht|ht
  · refine Or.inl ⟨ht,?_⟩
    rw [ht,mul_zero] at h
    exact (mul_eq_zero.mp (show b₀*theta s₀ b₀=0 by unfold theta;linear_combination h)).resolve_left hb
  refine Or.inr ⟨by grind,?_⟩
  have hn : b₀+1≠0 := by grind
  apply (mul_eq_zero.mp (show (b₀+1)*_=0 from ?_)).resolve_left hn
  unfold theta
  grind

theorem forced_eight (hs : s₀≠0) (hs' : s₀+1≠0)
    (h : quartic s₀ b₀=(s₀+1)*t₀) (hb : b₀≠0) (hb' : b₀≠1)
    (he : t₀=0 ∨ t₀+s₀+1=0) (ht : twiced s₀ b₀=mirror s₀ t₀) : s₀^3+s₀+1=0 := by
  have hd := translate h
  have hx : s₀^2*(s₀+1)^8*(s₀^3+s₀+1)^2=0 := by
    have hm : s₀*(shift s₀ t₀ b₀)^2*quadratic s₀ t₀ (shift s₀ t₀ b₀)=
        (s₀+1)^4*test s₀ t₀ :=
      add_left_cancel (hd.symm.trans ht)
    clear ht hd
    rcases zero_either h hb hb' he with ⟨rfl,h₁⟩|⟨rfl,h₁⟩ <;>
      clear h he hb hb' hs hs' <;>
      unfold theta at h₁ <;>
      unfold quadratic shift test invariant at hm <;> grind
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hs')))

end Witt

end Cotangent
