module

public import Addenda.Configurations.MissedPinned

/-!
# A single extra product label suffices to preserve failure of the predicted order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Missed

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid Turn.Copy
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ}


theorem model (hu : UnitSet A) (ho : 1∈A) (he : escape A) :
    ∃ N : ℕ,0<N ∧ N≤ceilingSize (A.card+1) ∧
    ∃ U V : ℂ → ℂ, U 1=1 ∧ A.image U⊆roots N ∧ Copy.Match A U V ∧ escape (A.image U) := by
  obtain ⟨x,hx,s,hs,hn⟩ := he
  let T := insert s A
  have ht : A⊆T := subset_insert _ _
  have hv : UnitSet T := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact prod_unit hu _ hs
    exact hu _ hz
  obtain ⟨N,hN,hb,U,V,h₁,hc,o⟩ := pinned hv (ht ho)
  have hA := (image_mono U ht).trans hc
  refine ⟨N,hN,hb.trans (ceilingSize_mono (card_insert_le _ _)),U,V,h₁,hA,smaller o ht,?_⟩
  have hv' : UnitSet (A.image U) := fun _ hz => roots_unit hN (hA hz)
  exact preserve o ht hu hv' ho h₁ hx hs (mem_insert_self ..) hn

theorem product_card (hu : UnitSet A) (hv : UnitSet (A.image U)) (o : Copy.Match A U V) :
    (products (A.image U)).card=(products A).card := by
  rw [←o.image_eq hu hv,card_image_of_injOn (o.labels.mono (to_full hu))]

theorem strict_size (hu : UnitSet A) (ho : 1∈A) (hn : 5≤A.card)
    (he : escape A) (h : ExactOrder A N) : (products A).card<N := by
  have hs : A⊆roots N := by
    let I : PlaneMap := AffineEquiv.refl ℝ ℂ
    have hi : A.image I=A := image_id
    have hv := h.fits.normal (L:=I) h.1 hn (by rwa [hi]) (by rwa [hi])
    rwa [hi] at hv
  have hp : products A⊆roots N := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
    rw [mem_roots h.1,mul_pow,(mem_roots h.1).mp (hs hx),(mem_roots h.1).mp (hs hy),one_mul]
  have hc := (card_le_card hp).trans_eq (card_roots h.1)
  rcases hc.eq_or_lt with hh|hh
  · have hm := h.1
    rw [←hh] at hm
    exact False.elim (((escape_iff hu ho hn hm).mp he) (hh.symm ▸ h.fits))
  exact hh

theorem strict_model (hu : UnitSet A) (ho : 1∈A) (hn : 5≤A.card) (he : escape A) :
    ∃ N : ℕ,(products A).card<N ∧ N≤ceilingSize (A.card+1) ∧
      ∃ U V : ℂ → ℂ,Copy.Match A U V ∧ UnitSet (A.image U) ∧ ExactOrder (A.image U) N := by
  obtain ⟨M,hM,hb,U,V,h₁,hc,o,hv⟩ := model hu ho he
  have hf : FitsOrder (A.image U) M := ⟨AffineEquiv.refl ℝ ℂ,by
    rw [show (A.image U).image (AffineEquiv.refl ℝ ℂ)=A.image U from image_id];exact hc⟩
  have hn' : 5≤(A.image U).card := by rwa [card_image_of_injOn o.inj]
  obtain ⟨N,hN⟩ := hf.least hM hn'
  have hw : UnitSet (A.image U) := fun _ hz => roots_unit hM (hc hz)
  have hh := strict_size hw (mem_image.mpr ⟨_,ho,h₁⟩) hn' hv hN
  rw [product_card hu hw o] at hh
  exact ⟨N,hh,(hN.min hM hf).trans hb,U,V,o,hw,hN⟩

end Turn.Missed

end Directions
