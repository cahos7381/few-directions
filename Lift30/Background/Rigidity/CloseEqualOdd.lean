module

public import Lift30.Background.Rigidity.CloseEqualRatio

/-!
# The single exceptional affine class for an odd number of points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


theorem presentation : Attained S j ↔
    ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(S.image F) ∧
      vacancies (S.image F) i=j := by
  constructor
  · rintro ⟨P,F,i,rfl,hx,hv⟩
    exact ⟨F.symm,i,by rw [image_affine_symm];exact ⟨hx,hv⟩⟩
  rintro ⟨F,i,hx,hv⟩
  exact ⟨_,F.symm,i,image_affine_symm ..,hx,hv⟩

theorem centre_map (h : Critical.Central S) (F : PlaneMap) :
    Critical.Central (S.image F) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨F z,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨_,hz y hy,?_⟩
  have ht := affine_sub F (2*z-y) z
  rw [show 2*z-y-z=-(y-z) by ring,map_neg,←affine_sub] at ht
  linear_combination ht

theorem low_triple (hn : 5≤P.card) (he : OnEllipse P)
    (hm : (lines P).card+4=2*P.card) (hf : ¬FitsOrder P (lines P).card)
    (h : Attained P 4) :
    (Even P.card ∧ Critical.Central P) ∨
      (ExactOrder P (2*P.card-2) ∧ ∃ r, 1<r ∧ P.card=3*r+1 ∧
        affineClass P=affineClass (tripleArc r)) := by
  obtain ⟨A,F,i,ha,hx,hv⟩ := h
  have hc : A.card=P.card := by rw [←ha,card_image_of_injective _ F.injective]
  have hl : (lines A).card=(lines P).card := by rw [←ha,card_lines_affine]
  have hu : OnEllipse A := by
    obtain ⟨L,hL⟩ := he
    exact ⟨F.trans L,fun _ hy => hL _ (ha.subset (mem_image_of_mem _ hy))⟩
  have hr : ¬FitsOrder A (lines A).card := by
    rintro ⟨L,hL⟩
    apply hf
    refine ⟨F.symm.trans L,?_⟩
    rw [←hl,←ha]
    change (A.image F).image (L ∘ F.symm)⊆_
    rw [←image_image,image_affine_symm]
    exact hL
  rcases low_shape (P:=A) (by omega) hu hx (by omega) hv.le hr with ⟨he,hs⟩|⟨-,ho,L,r,δ,ht,hm',f⟩
  · exact .inl ⟨hc ▸ he,ha ▸ centre_map hs F⟩
  right
  rw [←ha,card_image_of_injective _ F.injective,affineClass_image]
  refine ⟨exact_image ho _,r,ht,hm',?_⟩
  rw [←affineClass_image L A]
  exact f.triple ht ⟨A,L,i,rfl,hx,hv⟩

end Turn.Rim

end Directions
