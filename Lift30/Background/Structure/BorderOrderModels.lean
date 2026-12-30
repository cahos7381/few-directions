module

public import Lift30.Background.Structure.BorderOrderKeys

/-!
# From integer parameters to actual affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def shiftClass (q N i : ℕ) := affineClass (staggered (base N^i) q)
def holeClass (q N i : ℕ) := affineClass (punctured (base N^i) q)

theorem shift_data (hq : 3≤q) (hN : 4*q-2<N) (ha : i∈shiftKeys q N) :
    Even N ∧ IsPrimitiveRoot ((base N^i)^2) (N/2) ∧
    Distinct ((base N^i)^2) (2*q) ∧ (q:ℝ)*angle (base N^i)<pi := by
  obtain ⟨he,hi,hl,hc,ht⟩ := shift_key.mp ha
  have h := (square_base (by omega) he).mpr hc
  refine ⟨he,h,large_step h ?_,(integer_even (by omega) hl.le).mpr ht⟩
  obtain ⟨_,_⟩ := he
  omega

theorem hole_data (hN : 4*q<N) (ha : i∈holeKeys q N) :
    IsPrimitiveRoot (base N^i) N ∧ Distinct (base N^i) (4*q+1) ∧
    ((2*q+1:ℕ):ℝ)*(pi-angle (base N^i))<pi := by
  obtain ⟨hi,hl,hc,ht⟩ := hole_key.mp ha
  have h := (base_prim (by omega : 0<N)).pow_of_coprime i hc
  exact ⟨h,large_step h (by omega),(integer_odd (by omega) hl.le).mpr ht⟩

theorem shift_model (hq : 3≤q) (hN : 4*q-2<N) (ha : i∈shiftKeys q N) :
    shiftClass q N i∈classes (2*q) N := by
  obtain ⟨he,h,hd,hw⟩ := shift_data hq hN ha
  have hu := base_unit (by omega : 0<N) i
  have hc := staggered_count hu hq hd
  have hs : Windows (staggered (base N^i) q) :=
    .inl ⟨AffineEquiv.refl _ _,_,_,hc,hu,hd,hw,image_id⟩
  refine ⟨_,hc,hs.boundary (by omega),?_,rfl⟩
  exact (staggered_minimum (by omega) (by omega) hu
    (F:=AffineEquiv.refl _ _) (q:=q) image_id (by omega)).mpr ⟨he,h⟩

theorem hole_model (hq : 3≤q) (hN : 4*q<N) (ha : i∈holeKeys q N) :
    holeClass q N i∈classes (2*q+1) N := by
  obtain ⟨h,hd,hw⟩ := hole_data hN ha
  have hu := base_unit (by omega : 0<N) i
  have hc := missing_count hu (by omega) hd
  have hs : Windows (punctured (base N^i) q) :=
    .inr ⟨AffineEquiv.refl _ _,_,_,hc,hu,hd,hw,image_id⟩
  refine ⟨_,hc,hs.boundary (by omega),?_,rfl⟩
  exact (punctured_minimum (by omega) (by omega) hu
    (F:=AffineEquiv.refl _ _) (q:=q) image_id (by omega)).mpr h

end Turn.Margin

end Directions
