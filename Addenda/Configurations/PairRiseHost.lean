module

public import Addenda.Configurations.PairRiseBands

/-!
# Realizing normalized circle examples using an adjacent pair of polygon labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


theorem normalized (hn : 5≤S.card) (hp : 0<N) (hs : S⊆roots N)
    (ho : 1∈S) (hg : IsPrimitiveRoot g N) (hx : g∈S)
    (hc : (products S).card=m) (hv : Certificate S j) :
    Realized S.card m j N := by
  have hu : UnitSet S := fun _ ha => roots_unit hp (hs ha)
  have he : FitsOrder S N := ⟨AffineEquiv.refl _ _,by
    rw [show S.image (AffineEquiv.refl ℝ ℂ)=S from image_id];exact hs⟩
  have ht : ExactOrder S N := by
    refine ⟨hp,fun k hk => ⟨?_,he.more hp hk⟩⟩
    rintro ⟨L,hL⟩
    exact need_factor hk hn hu hg ho hx hL
  obtain ⟨F,hx',ha⟩ := hv.realize hu
  have hE := exact_image ht F
  exact ⟨_,card_image_of_injective _ F.injective,hE.fits.ellipse hp,hx',
    by rw [card_lines_affine,card_lines,←prod_card,hc],ha,hE⟩

theorem from_neighbors (hN : 3≤N) (hs : S⊆roots N) (ha : s∈products S)
    (hb : t∈products S) (he : s*Margin.base N=t)
    (ht : tally S s+tally S t+j=2*S.card) : Certificate S j := by
  subst t
  have hn := base_close hN (Rim.product_in (by omega) hs) ha hb
  exact ⟨_,ha,_,hb,hn.1,hn.2,ht⟩

theorem on_arc (hN : 0<N) (hg : IsPrimitiveRoot g N) (n : ℕ) :
    arc g n⊆roots N := by
  intro x hx
  obtain ⟨i,-,rfl⟩ := mem_arc.mp hx
  exact power_root hN hg.pow_eq_one _

end Turn.Rise

end Directions
