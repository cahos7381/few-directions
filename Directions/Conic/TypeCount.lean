module

public import Directions.Conic.TypeFour

/-!
# Affine symmetry counts of the two exceptional types
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Single.aut (hs : Single P) (hn : 5≤P.card) :
    (automorphisms P).ncard=2 := by
  obtain ⟨F,g,hg,hd,ha⟩ := hs
  rw [transport_count F,ha]
  have he : automorphisms (arc g P.card)={Symmetry.rotation 1,Symmetry.reflection (g^(P.card-1))} := by
    ext L
    simp only [automorphisms,Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff,Symmetry.rotation_one]
    exact single_motion hn hg hd
  rw [he]
  exact Set.ncard_pair (distinct_motion one_ne_zero (pow_ne_zero _ (unit_ne hg)))

theorem Paired.even_aut (hp : Paired P) (hn : 5≤P.card) (he : Even P.card) :
    (automorphisms P).ncard=4 := by
  obtain ⟨F,g,hg,hd,ha⟩ := hp
  obtain ⟨q,hq⟩ := he
  rw [transport_count F,ha,show (P.card+1)/2=q by omega,show P.card/2=q by omega]
  rw [show P.card=2*q by omega] at hd
  rw [four_actions (by omega) hg hd]
  exact four (pow_ne_zero _ (unit_ne hg))

theorem Paired.odd_aut (hp : Paired P) (hn : 5≤P.card) (he : Odd P.card) :
    (automorphisms P).ncard=1 := by
  obtain ⟨F,g,hg,hd,ha⟩ := hp
  obtain ⟨q,hq⟩ := he
  rw [transport_count F,ha,show (P.card+1)/2=q+1 by omega,show P.card/2=q by omega]
  rw [show P.card-1=2*q by omega] at hd
  have hh : automorphisms (twinSet g (-1) (q+1) q)={AffineEquiv.refl _ _} := by
    ext L
    exact odd_motion (by omega) hg hd
  rw [hh,Set.ncard_singleton]

end Turn.Shapes

end Directions
