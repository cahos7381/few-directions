module

public import Addenda.Incidence.Trine4Classify

/-!
# First moments separate the two families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

theorem chord (O : Ordered h Y α β γ) : ‖β-γ‖ ≠ 1 := by
  intro he
  have hs : β^3=(-γ)^3 := equilateral (roots_unit O.pos (O.sub O.second))
    (by rw [norm_neg,roots_unit O.pos (O.sub O.third)])
    (show ‖-(β-γ)‖=1 by rw [norm_neg,he]) (by ring)
  apply O.yz
  apply O.clean.inj O.pos O.sub O.third O.second
  have ht : 3 ∣ conductor := by decide
  have hc : β^conductor=(-γ)^conductor := by
    obtain ⟨k,hk⟩ := ht
    rw [hk,pow_mul,pow_mul,hs]
  exact hc.trans ((by decide : Even conductor).neg_pow _)

theorem linear_sum (Q : TripleSet h Y) (ha : α ∈ Y) (hq : q ∈ roots h) :
    (∑ x ∈ rotate q (flower Y α), x) = q*∑ y ∈ Y, y := by
  obtain ⟨β,γ,O⟩ := order_first Q ha
  rw [sum_rot (unit_ne (roots_unit Q.pos hq)),Blossom.sum_eq O]

theorem disjoint (Q : TripleSet h Y) (ha : quadratic h Y X) (hb : linear h Y X) : False := by
  obtain ⟨α,β,γ,q,O,hq,_,rfl⟩ := ha
  obtain ⟨_,δ,hd,r,hr,_,he⟩ := hb
  have hs := linear_sum Q hd hr
  rw [←he,sum_rot (unit_ne (roots_unit Q.pos hq)),seed_sum O,←mul_assoc] at hs
  have ht := mul_right_cancel₀ Q.reference.ne hs
  have hv := roots_unit Q.pos hr
  rw [←ht,norm_mul,roots_unit Q.pos hq,one_mul] at hv
  exact chord O hv

end Four

end Trine

end Trace

end Directions
