module

public import Addenda.Counting.Critical28Double

/-!
# A sharp exponential separation between the largest and remaining shape counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

theorem strength (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hk : 3≤k) (hn : ¬Punctured T k) :
    2*(catalogue T).card * 2^(k-k/3-9) < (primitiveWords k).card := by
  by_cases hl : k≤12
  · rw [show k-k/3-9=0 by omega,pow_zero,mul_one]
    exact strict ht hr hw hk hn
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (residual ht hr hw (by omega) hn)))
  apply lt_of_lt_of_le _ (half_words (by omega))
  rw [←mul_assoc 2 112,mul_assoc (2*112),←pow_add,
    show k/3+(k-k/3-9)=k-9 by omega,show k-1=8+(k-9) by omega,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

theorem lower (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (catalogue T).card*turns (k*h) h n ≤ (fibre T h n).ncard*4 := by
  have hsub := circular_sub ht ⟨k-1,by omega⟩ hh hw
  have he := Set.ncard_le_ncard hsub (fibre_finite ht hr hh hn hw)
  rw [Set.ncard_coe_finset] at he
  exact (sandwich ht hr hh hk hw (by have := hn.1;omega)).2.trans
    (Nat.mul_le_mul_right _ he)

theorem upper (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) :
    (fibre T h n).ncard*2 ≤ (catalogue T).card*turns (k*h) h n := by
  rw [fibre_circular ht hr hh hk hn hw (fun h => hs h.2.2),Set.ncard_coe_finset]
  exact half_turns ht hr hh hk hw

theorem upper_rate (ht : UnitSet T) (hr : RigidChoice T) (hh : 0<h)
    (hk : 2*k=T.card+1) (hk' : 2≤k) (hn : large n T.card) (hw : T.card*h+7≤2*n)
    (hs : ¬Punctured T k) :
    (fibre T h n).ncard ≤ 56*2^(k/3)*turns (k*h) h n := by
  have he := (upper ht hr hh hk hn hw hs).trans
    (Nat.mul_le_mul_right _ (residual ht hr hk hk' hs))
  rw [mul_assoc 112] at he
  rw [mul_assoc 56]
  omega

end Critical

end Bands
end Directions
