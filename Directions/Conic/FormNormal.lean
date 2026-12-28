module

public import Directions.Conic.FormFlip

/-!
# Two normal forms up to an invertible real affine map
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


theorem Model.normal (o : Model (P.image F) g c p q) :
    ∃ L : PlaneMap, ∃ w : ℂ, ‖w‖=1 ∧
      (P.image L=arc w (p+q) ∨ P.image L=twinSet w (-1) p q) := by
  let H := multiplyBy _ (inv_ne_zero o.cnz)
  have he : P.image (F.trans H)=twinSet g c⁻¹ q p := by
    rw [←swap_runs o.cnz,←o.runs,image_image]
    rfl
  by_cases hi : c=g^p
  · exact ⟨F,g,o.gen,.inl (by rw [o.runs,hi,glue])⟩
  by_cases hj : c⁻¹=g^q
  · exact ⟨F.trans H,g,o.gen,.inl (by rw [he,hj,glue,add_comm])⟩
  rcases o.offsets (o.separate hi hj) with h|h|⟨hv,h⟩|⟨hv,h⟩
  · exact ⟨F,g,o.gen,.inr (by rw [o.runs,h])⟩
  · exact ⟨F,c,o.other,.inl (by rw [o.runs,interleave h o.lower o.upper])⟩
  · refine ⟨F.trans (Symmetry.reflection (g^q)),g,o.gen,.inr ?_⟩
    rw [←shifted o.gen hv,←h,←o.runs,image_image]
    rfl
  have hc : (c⁻¹)^2=g := by rw [inv_pow,h,inv_inv]
  exact ⟨F.trans H,c⁻¹,by rw [norm_inv,o.other,inv_one],.inl (by
    rw [he,interleave hc (by omega) (by omega),hv])⟩

def Single (P : Finset ℂ) :=
  ∃ F : PlaneMap, ∃ w : ℂ, ‖w‖=1 ∧ Distinct w (2*P.card-2) ∧
    P.image F=arc w P.card

def Paired (P : Finset ℂ) :=
  ∃ F : PlaneMap, ∃ w : ℂ, ‖w‖=1 ∧ Distinct (w^2) (P.card-1) ∧
    P.image F=twinSet w (-1) ((P.card+1)/2) (P.card/2)

end Turn.Shapes

end Directions
