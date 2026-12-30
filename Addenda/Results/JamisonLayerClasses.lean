module

public import Addenda.Configurations.LayerClassMaps

/-!
# Counting and distinguishing all admissible regular polygon stacks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Wheel

theorem jamison_layers_equiv {w : ℂ} (o : Stack g h k) (p : Stack w h k) :
    affineClass (layers g h k)=affineClass (layers w h k) ↔ angle (g^h)=angle (w^h) :=
  o.phase_eq p

theorem jamison_layers_symmetry (o : Stack g h k) (he : P.image F=layers g h k) :
    (automorphisms P).ncard=2*h := o.symmetries he

theorem jamison_layers_order (o : Stack g h k) (he : P.image F=layers g h k) :
    ExactOrder P N ↔ ∃ r, 2*k≤r ∧ N=h*r ∧ IsPrimitiveRoot (g^h) r :=
  o.order he

/-- At a prescribed least order h*r the class parameter is exactly a positive
numerator i with gcd(i,r)=1 and k*i<r, provided r≥2*k. -/
theorem jamison_layers_classes (hh : 3≤h) (hk : 2≤k) (hr : 2*k≤r) :
    Set.BijOn (fun i => affineClass (polygonStack h k r i))
      ↑(indices k r) (smallClasses h k r) ∧ (smallClasses h k r).ncard=(indices k r).card ∧
      (∀ i, i∈indices k r ↔ 0< i ∧ i.Coprime r ∧ k*i<r) :=
  ⟨class_bij hh hk hr,class_count hh hk hr,fun _ => index_mem hk⟩

end Directions
