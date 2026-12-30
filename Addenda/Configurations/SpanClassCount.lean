module

public import Addenda.Configurations.SpanClassMaps

/-!
# Counting unmarked affine classes and their symmetries
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

def family (q e N : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P : Finset ℂ, trimCase P q e N ∧ affineClass P=C}

def sample (q e N i : ℕ) := trim (Margin.base N^i) q e
def modelClass (q e N i : ℕ) := affineClass (sample q e N i)

theorem family_bij (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    Set.BijOn (modelClass q e N) ↑(holeKeys (q+e) N) (family q e N) := by
  have hp : 0<N := by omega
  have ho {i : ℕ} (hi : i∈holeKeys (q+e) N) : Piece (Margin.base N^i) q e N :=
    ⟨hq,ht,hN,step_of_key hp hi⟩
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact ⟨_,(trim_shape hq ht hN).mpr
      ⟨AffineEquiv.refl ℝ ℂ,Margin.base N^i,image_id,(ho hi).step⟩,rfl⟩
  · intro i hi j hj he
    exact Margin.same_index hp (hole_key.mp hi).2.1.le (hole_key.mp hj).2.1.le
      ((cos_iff (base_unit hp i) (base_unit hp j)).mpr (((ho hi).equiv (ho hj)).mp he))
  rintro C ⟨P,hp',rfl⟩
  obtain ⟨F,w,hF,hw⟩ := (trim_shape hq ht hN).mp hp'
  obtain ⟨i,hi,hh⟩ := key_of_step (by omega : 3≤N) hw
  have hv : Piece w q e N := ⟨hq,ht,hN,hw⟩
  exact ⟨i,hi,((affineClass_eq_iff.mpr ⟨F,hF⟩).trans ((hv.equiv (ho hi)).mpr hh)).symm⟩

theorem family_size (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    (family q e N).ncard=(holeKeys (q+e) N).card := by
  rw [←(family_bij hq ht hN).ncard_eq,Set.ncard_coe_finset]

theorem family_symmetry (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N)
    (hp : trimCase P q e N) : (automorphisms P).ncard=1 := by
  obtain ⟨F,w,hF,hw⟩ := (trim_shape hq ht hN).mp hp
  have o : Piece w q e N := ⟨hq,ht,hN,hw⟩
  rw [transport_count F,hF]
  have hh : automorphisms (trim w q e)={AffineEquiv.refl _ _} := by
    ext L
    exact o.motion
  rw [hh,Set.ncard_singleton]

end Turn.Span

end Directions
