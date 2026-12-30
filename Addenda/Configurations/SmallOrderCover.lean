module

public import Addenda.Configurations.SmallOrderRoot

/-!
# A bounded family of angular types covers the entire order spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

variable [NeZero n]

theorem cover (hn : 5≤n) (hr : Realized n m k J) :
    ∃ N≤ceilingSize n,∃ A∈indices n N,eligible m k N A ∧ J∈AngleSieve.spectrum 0 (frac n N A) := by
  obtain ⟨P,hc,he,hx,hm,hk,hJ⟩ := hr
  have hP : Regular P := ⟨he.general,hx⟩
  obtain ⟨F,hu,ho⟩ := Frequency.normalize he (by omega)
  have hi := angles_inj hu
  have hf := Ranging.normal ho
  have hf' : Fintype.card (P.image F)=n := by
    rw [Fintype.card_coe,card_image_of_injective _ F.injective,hc]
  obtain ⟨N,⟨z,hz⟩,hb⟩ := initial (anchor ho) (angles (P.image F))
  rw [hf'] at hb
  obtain ⟨A,ha,e,hh,hp⟩ := name hf hi hz hf'
  have ht := marked_spectrum hu ho (by rw [card_image_of_injective _ F.injective,hc];exact hn)
    (Margin.exact_image hJ F)
  refine ⟨N,hb,A,ha,?_,by rw [hh.eq];exact ht⟩
  obtain ⟨U,V,hv,hs,_,hw⟩ := copy_angles hu ho (hz.normal hf) hz.2.2
  obtain ⟨G,D,hg,hl⟩ := lift_match hP hu (by omega) hv hs
  have hr : member n (gapData m 0 k) (P.image G) :=
    ⟨(card_image_of_injOn hg.inj).trans hc,ellipse_back hl ⟨AffineEquiv.refl ℝ ℂ,hs⟩,
      hg.new.sep,hg.count.trans hm,(hg.gaps 0).trans hk⟩
  rw [←encode_image hf hz ha e hp hw] at hl
  obtain ⟨L,hL⟩ := affineClass_eq_iff.mp hl
  exact eligible_of_host hn ha hr hL

theorem spectrum_iff (hn : 5≤n) :
    Realized n m k J ↔ ∃ N≤ceilingSize n,∃ A∈indices n N,
      eligible m k N A ∧ J∈AngleSieve.spectrum 0 (frac n N A) := by
  refine ⟨cover hn,?_⟩
  rintro ⟨N,_,A,ha,he,hj⟩
  exact eligible_spectrum hn ha he hj

end Turn.SmallOrders

end Directions
