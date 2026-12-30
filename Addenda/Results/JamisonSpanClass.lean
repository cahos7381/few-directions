module

public import Addenda.Configurations.SpanClassOrbit

/-!
# Affine classes, stabilizers and labelled subsets in the odd interior
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Margin Turn.Span
variable {q e : ℕ}

theorem jamison_polygon_placements (hn : 5≤P.card) (hN : 0<N) (ha : FitsOrder P N) :
    {S : Finset ℂ | S⊆roots N ∧ affineClass P=affineClass S}.ncard *
      (automorphisms P).ncard=2*N :=
  host_count hn hN ha

theorem jamison_family_placements {U : Set (Set (Finset ℂ))} (hN : 0<N)
    (hu : ∀ C∈U,∃ A, affineClass A=C ∧ 5≤A.card ∧ FitsOrder A N ∧ (automorphisms A).ncard=k) :
    {S : Finset ℂ | S⊆roots N ∧ affineClass S∈U}.ncard*k=U.ncard*(2*N) :=
  class_total hN hu

theorem jamison_pair_classes (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    Set.BijOn (modelClass q e N) ↑(holeKeys (q+e) N) (Span.family q e N) ∧
      (Span.family q e N).ncard=(holeKeys (q+e) N).card :=
  ⟨family_bij hq ht hN,family_size hq ht hN⟩

theorem jamison_pair_symmetry (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N)
    (hp : P.card=2*q+1) (hm : (lines P).card=4*q+2*e)
    (ho : ExactOrder P N) (ha : Attained P 2) : (automorphisms P).ncard=1 :=
  family_symmetry hq ht hN ⟨hp,hm,ho,ha⟩

theorem jamison_pair_subsets (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    {S : Finset ℂ | S⊆roots N ∧ S.card=2*q+1 ∧ (lines S).card=4*q+2*e ∧
      ExactOrder S N ∧ Attained S 2}.ncard=(holeKeys (q+e) N).card*(2*N) :=
  all_subsets hq ht hN

end Directions
