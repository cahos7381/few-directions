module

public import Directions.NearMinimum.LowRowsRelations

/-!
# Consequences of four distinct starts with nonzero sum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

def invariant (t u : ℂ) : Prop := (t*conj t)^2=t^3*conj u+(conj t)^3*u

namespace Relations
variable {t x w u : ℂ} (h : Relations p H t x w u)
include h

theorem cross (ht : t≠0) : w*p=t*(H*conj p) := by
  have hu : u≠0 := left_ne_zero_of_mul_eq_one h.unit
  have hn : conj t ≠ 0 := by simpa using ht
  apply mul_left_cancel₀ (mul_ne_zero hu hn)
  linear_combination -w*h.top+t*h.low

theorem align (ht : t≠0) : conj w*p=conj t*conj p := by
  apply mul_left_cancel₀ (mul_ne_zero ht h.alive)
  linear_combination -p*h.corner+conj t*h.cross ht

theorem symmetric (ht : t≠0) (hp : p≠0) :
    w=t*(p/conj p) ∧ H=(p/conj p)^2 ∧ H*conj p=(p/conj p)*p := by
  have hn : conj p≠0 := by simpa using hp
  have he := congrArg (conj : ℂ → ℂ) (h.align ht)
  simp only [map_mul,starRingEnd_self_apply] at he
  have hw : w=t*(p/conj p) := by rw [←mul_div_assoc];exact (eq_div_iff hn).mpr he
  have hm : H*conj p=(p/conj p)*p := by
    apply mul_left_cancel₀ ht
    rw [←h.cross ht,←mul_assoc,←hw]
  refine ⟨hw,?_,hm⟩
  apply mul_right_cancel₀ hn
  rw [hm,sq,mul_assoc,div_mul_cancel₀ _ hn]

theorem compatible (hp : p≠0) : invariant t u := by
  by_cases ht : t=0
  · simp [invariant,ht]
  have htop := congrArg (conj : ℂ → ℂ) h.top
  simp only [map_mul,starRingEnd_self_apply] at htop
  have hn : conj p≠0 := by simpa using hp
  unfold invariant
  apply mul_right_cancel₀ hn
  linear_combination -t*conj t*h.side + t^2*htop + conj w*conj t*h.top +
    (u*conj t^2-t^2*conj t)*h.align ht

end Relations

end CompleteViews.Floor

end Directions
