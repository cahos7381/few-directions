module

public import Lift30.Background.Orders.SightJump

/-!
# An affine formulation and a sufficient condition involving only directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem density (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : k^3*constant < P.card) (he : P.card^2 ≤ k*countPairs P) : orient P :=
  jump hg hn hm (positive_density (by omega) hk he)

theorem many_codes (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hr : P.card^2*constant < ((rationalCodes P).card-slack P)^3) : orient P := by
  apply jump hg hn hm
  have h₁ := Nat.pow_le_pow_left (rays hg) 3
  rw [mul_pow] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left hr (pow_pos (by omega : 0<P.card) 3)
  linarith only [h₁,h₂]

theorem third (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (hk : (3*k)^3*constant < P.card)
    (hr : (k+1)*(lines P).card ≤ 3*k*(rationalCodes P).card) : orient P := by
  apply density hg hn hm hk
  have hl := Jet.lower hg (by omega)
  have hs : 3*slack P ≤ (lines P).card := by unfold slack;omega
  have h₁ : P.card ≤ 3*k*((rationalCodes P).card - slack P) := by
    have hv : (rationalCodes P).card ≤ (rationalCodes P).card - slack P + slack P := by omega
    linarith only [Nat.mul_le_mul_left k hs,Nat.mul_le_mul_left (3*k) hv,hr,hl]
  calc
    _ ≤ P.card * (3*k*((rationalCodes P).card - slack P)) := by rw [sq];gcongr
    _ = 3*k*(P.card*((rationalCodes P).card - slack P)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (rays hg)

theorem affine_jump (hg : General P) (hn : 2000 ≤ P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card)
    (he : P.card^5*constant < (countPairs (P.image F))^3) : fits P := by
  have hv := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  exact Ray.map_fits F (jump (hg.image_affine F) (by omega) (by omega)
    (by rwa [hv])).1.fits

end Sight

end Directions
