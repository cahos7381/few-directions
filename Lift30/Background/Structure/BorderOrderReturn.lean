module

public import Lift30.Background.Structure.BorderOrderResidues

/-!
# Returning from the class count to the original slope formulation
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


theorem exact_image (he : ExactOrder P N) (F : PlaneMap) :
    ExactOrder (P.image F) N := by
  refine ⟨he.1,fun j hj => ?_⟩
  rw [←he.2 j hj]
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨F.trans G,by rw [image_image] at hG;exact hG⟩
  rintro ⟨G,hG⟩
  refine ⟨F.symm.trans G,?_⟩
  rw [image_image,Function.comp_def]
  simpa using hG

theorem class_exists (hn : 6≤n) (hN : 2*n-2<N) :
    (classes n N).Nonempty ↔
      (Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N)) := by
  rcases Nat.even_or_odd n with ⟨q,hq⟩|⟨q,hq⟩
  · have he : n=2*q := by omega
    have hq' : 3≤q := by omega
    have hl : 4*q-2<N := by omega
    rw [he,←(shift_bij hq' hl).image_eq,Set.image_nonempty,coe_nonempty,shift_exists hq' hl]
    have ht : Even (2*q) := ⟨q,by omega⟩
    simp [ht,←Nat.not_even_iff_odd]
  have he : n=2*q+1 := by omega
  have hq' : 3≤q := by omega
  have hl : 4*q<N := by omega
  rw [he,←(hole_bij hq' hl).image_eq,Set.image_nonempty,coe_nonempty,hole_exists hq' hl]
  have ht : Odd (2*q+1) := ⟨q,rfl⟩
  simp [ht,Nat.not_even_iff_odd.mpr ht]

theorem to_class (hn : 6≤n) (hN : 2*n-2<N) (hp : P.card=n)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card=2*n-2)
    (hv : vacancies P i=2) (he : ExactOrder P N) :
    affineClass P∈classes n N := by
  have hf : ¬FitsOrder P (lines P).card := fun h => by
    have := he.min (by omega) h
    omega
  exact ⟨P,hp,⟨he.fits.ellipse he.1,by omega,hf,AffineEquiv.refl _ _,i,
    by rw [show P.image (AffineEquiv.refl ℝ ℂ)=P from image_id];exact hx,
    by rw [show P.image (AffineEquiv.refl ℝ ℂ)=P from image_id];exact hv⟩,he,rfl⟩

theorem class_realized (hn : 6≤n) (h : (classes n N).Nonempty) :
    Realized n (2*n-2) 2 N := by
  obtain ⟨C,P,hp,ho,he,-⟩ := h
  obtain ⟨-,hm,-,F,hx,hv⟩ := (ho.windows (by omega)).first (by omega)
  have hh := exact_image he F
  exact ⟨_,by rw [card_image_of_injective _ F.injective,hp],hh.fits.ellipse hh.1,hx,
    by rw [card_lines_affine];omega,hv,hh⟩

end Turn.Margin

end Directions
