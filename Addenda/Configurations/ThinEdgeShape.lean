module

public import Addenda.Configurations.ThinEdgeFull

/-!
# A complete shape test with one unit of excess, including the odd defect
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


theorem one_extra (hn : 5≤P.card) (hh : 5≤h) :
    (OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧ (lines P).card+h=2*P.card ∧
      j≤h+1 ∧ Attained P j) ↔ j=h+h%2 ∧ LayerType P h := by
  constructor
  · rintro ⟨he,hf,hm,hj,A,F,i,rfl,hx,rfl⟩
    rw [card_image_of_injective _ F.injective] at hn
    rw [card_lines_affine] at hf
    rw [card_image_of_injective _ F.injective,card_lines_affine] at hm
    have hs : OnEllipse A := by
      obtain ⟨L,hL⟩ := he
      exact ⟨F.trans L,fun _ hy => hL _ (mem_image_of_mem _ hy)⟩
    have hu : ¬FitsOrder A (lines A).card := by
      rintro ⟨L,hL⟩
      apply hf
      refine ⟨F.symm.trans L,?_⟩
      change (A.image F).image (L ∘ F.symm)⊆_
      rw [←image_image,image_affine_symm];exact hL
    obtain ⟨hv,k,g,o,ha,L,hL⟩ := low_fits hn hs hx hu hh hm hj
    refine ⟨hv,k,g,o,ha,F.symm.trans L,?_⟩
    change (A.image F).image (L ∘ F.symm)=_
    rw [←image_image,image_affine_symm,hL]
  rintro ⟨rfl,hp⟩
  obtain ⟨he,hf,hm,ha⟩ := hp.gives
  exact ⟨he,hf,hm,by omega,ha⟩

theorem quantity (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hh : 5≤h) (hm : (lines P).card+h=2*P.card) (hj : vacancies P i≤h+1)
    (ho : ExactOrder P N) (hl : (lines P).card<N) :
    vacancies P i=h+h%2 ∧ 2*h≤P.card ∧ h∣P.card ∧ h∣N := by
  have he := ho.fits.ellipse ho.1
  have := n_lower (P:=P) ⟨he.general,hx⟩ (by omega)
  have hf : ¬FitsOrder P (lines P).card := fun ha => hl.not_ge (ho.min (by omega) ha)
  obtain ⟨hv,k,g,o,-,F,hF⟩ := low_fits hn he hx hf hh hm hj
  have hs := (o.record hF).1
  exact ⟨hv,(Nat.mul_le_mul_right _ o.width).trans hs.ge,⟨k,by rw [hs,mul_comm]⟩,
    ((layers_order hn o.pos o.width o.unit hF ho.1).mp ho.fits).1⟩

end Turn.Wheel

end Directions
