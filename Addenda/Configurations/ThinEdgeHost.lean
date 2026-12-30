module

public import Addenda.Configurations.ThinEdgeBuild

/-!
# Identifying unmarked affine classes at the first relaxed threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals

variable {H' : ℕ}


def outsideClasses (h k r : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P : Finset ℂ, P.card=k*h ∧ (lines P).card+h=2*P.card ∧
    ¬FitsOrder P (lines P).card ∧ ExactOrder P (h*r) ∧
    (∃ j≤h+1, Attained P j) ∧ affineClass P=C}

theorem outside_eq (hh : 5≤h) (hk : 2≤k) : outsideClasses h k r=smallClasses h k r := by
  have h' := Nat.mul_le_mul hk hh
  ext C
  constructor
  · rintro ⟨P,hp,hm,hf,ho,⟨j,hj,ha⟩,he⟩
    have ht := (one_extra (P:=P) (j:=j) (by omega) hh).mp
      ⟨ho.fits.ellipse ho.1,hf,hm,hj,ha⟩
    exact ⟨P,hp,ht.2,ho,he⟩
  rintro ⟨P,hp,ht,ho,he⟩
  obtain ⟨-,hf,hm,ha⟩ := ht.gives
  exact ⟨P,hp,hm,hf,ho,⟨_,by omega,ha⟩,he⟩

theorem plus_symmetry (hn : 5≤P.card) (he : OnEllipse P) (hf : ¬FitsOrder P (lines P).card)
    (hh : 5≤h) (hm : (lines P).card+h=2*P.card)
    (hj : j≤h+1) (ha : Attained P j) :
    (automorphisms P).ncard=2*h := by
  obtain ⟨-,k,g,o,-,F,hF⟩ := (one_extra hn hh).mp ⟨he,hf,hm,hj,ha⟩
  exact o.symmetries hF

end Turn.Wheel

end Directions
