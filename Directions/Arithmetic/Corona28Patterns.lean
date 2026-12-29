module

public import Directions.Arithmetic.Corona28Quotient
public import Directions.NearMinimum.LowCounts

/-!
# The projective class of every low-direction centred configuration

A normalized direction set consists of all 2qh-th roots with one h-orbit
removed. It remembers q and h but neither the choice of antipodal
transversal nor the vertices deleted, nor even whether the centre is present.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase

variable {P Q R S T D : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}

theorem Aligned.refl (P : Finset ℂ) : Aligned P P :=
  ⟨AffineEquiv.refl _ _,by change lines (P.image id) = _;rw [image_id]⟩

theorem Aligned.symm (ha : Aligned P Q) : Aligned Q P := by
  obtain ⟨F,hF⟩ := ha.witness
  exact ⟨F.symm,lines_eq_iff.mpr (by rw [codes_move,←hF,←codes_move,image_affine_symm])⟩

theorem Aligned.trans (ha : Aligned P Q) (hb : Aligned Q R) : Aligned P R := by
  obtain ⟨F,hF⟩ := ha.witness
  obtain ⟨G,hG⟩ := hb.witness
  refine ⟨F.trans G,lines_eq_iff.mpr ?_⟩
  change codes (P.image (G ∘ F)) = _
  rw [←image_image,codes_move G,hF,←codes_move,hG]

theorem Aligned.card (ha : Aligned P Q) : (lines P).card=(lines Q).card := by
  obtain ⟨F,hF⟩ := ha
  rw [←card_lines_affine F,hF]

/-- The conventional minus sign comes from coding a chord of the unit
circle by minus the product of its endpoints. -/
def wheel (q h : ℕ) : Finset ℂ :=
  (roots (2*(q*h)) \ layer h (target (q*h))).image (-·)

/-- The same set of directions is obtained with or without the centre. -/
theorem template_codes (hs : Template S (q*h) h) (hd : D ⊆ S)
    (ht : 2*D.card+3 ≤ h) :
    codes (trimmed S D) = wheel q h ∧ codes (S\D) = wheel q h ∧ Exact (wheel q h) h := by
  have ho := hs.properties.1
  obtain ⟨T,_,hT,he⟩ := hs.toMarked.down ho hs.count
  have hf : Fits (S\D) T q h :=
    ⟨hT,ho,by rw [←he];exact sdiff_subset,by rw [←he,Finset.sdiff_sdiff_eq_self hd];exact ht⟩
  have hprod : S*S ⊆ roots (2*(q*h)) := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
    exact mul_mem_roots hs.twice (hs.sub hu) (hs.sub hv)
  have hw : wheel q h = (S*S).image (-·) := by
    rw [wheel,←hs.toMarked.gaps hs.count,holes,Finset.sdiff_sdiff_eq_self hprod]
  have hd' : (lift h (T*T)).image (-·) = wheel q h := by
    rw [hw,lift_product ho.pos hT.units,←he]
  refine ⟨hf.directions.trans hd',hf.chords.trans hd',?_⟩
  rw [hw]
  intro x
  rw [←hs.product_period]
  constructor
  · intro hx z hz
    obtain ⟨w,hw,hew⟩ := mem_image.mp (hx _ (mem_image_of_mem _ hz))
    rw [mul_neg,neg_inj] at hew
    exact hew ▸ hw
  intro hx z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,hx w hw,(mul_neg ..).symm⟩

theorem pattern_frame (hs : InPattern P p q h) :
    ∃ (F : PlaneMap) (S D : Finset ℂ), F p = 0 ∧ P.image F = trimmed S D ∧
      Template S (q*h) h ∧ D ⊆ S ∧ 2*D.card+3 ≤ h := by
  obtain ⟨F,B,T,hp,he,hb⟩ := hs
  obtain ⟨G,hg,hs⟩ := hb.template
  refine ⟨F.trans G,_,(lift h T \ B).image G,?_,?_,hs,image_mono _ sdiff_subset,?_⟩
  · change G (F p)=0
    rwa [hp]
  · change P.image (G ∘ F) = _
    rw [←image_image,he,image_insert,hg,trimmed,image_sdiff _ _ G.injective,
      Finset.sdiff_sdiff_eq_self (image_mono _ hb.sub)]
  rw [card_image_of_injective _ G.injective]
  exact hb.few

theorem pattern_codes (hs : InPattern P p q h) :
    3 ≤ h ∧ Exact (wheel q h) h ∧ ∃ F : PlaneMap, F p = 0 ∧
      codes (P.image F) = wheel q h ∧ codes ((P.erase p).image F) = wheel q h := by
  obtain ⟨F,S,D,hp,he,hS,hd,ht⟩ := pattern_frame hs
  obtain ⟨hf,hg,hx⟩ := template_codes hS hd ht
  refine ⟨by omega,hx,F,hp,by rw [he,hf],?_⟩
  have hz : (0:ℂ) ∉ S\D := fun h => unit_ne (hS.units _ (mem_sdiff.mp h).1) rfl
  rw [image_erase F.injective,he,hp,trimmed,erase_insert hz,hg]

theorem of_frame (hf : codes (P.image F) = D) (hg : codes (Q.image G) = D) : Aligned P Q := by
  apply (aligned_change F G).mp
  refine ⟨AffineEquiv.refl _ _,lines_eq_iff.mpr ?_⟩
  change codes ((P.image F).image id) = _
  rw [image_id,hf,hg]

theorem erase_aligned (hs : InPattern P p q h) : Aligned (P.erase p) P := by
  obtain ⟨_,_,F,_,hf,hg⟩ := pattern_codes hs
  exact of_frame hg hf

theorem aligned_patterns (hs : InPattern P a q h) (ht : InPattern Q b r k) :
    Aligned P Q ↔ q=r ∧ h=k := by
  obtain ⟨hh,hu,F,_,hf,_⟩ := pattern_codes hs
  obtain ⟨hk,hv,G,_,hg,_⟩ := pattern_codes ht
  constructor
  · intro ha
    have hd := ha.card
    rw [hs.valid.2.2,ht.valid.2.2] at hd
    have hu' : Exact (codes (P.image F)) h := hf.symm ▸ hu
    have hv' : Exact (codes (Q.image G)) k := hg.symm ▸ hv
    obtain rfl := (ha.change F G).order (by omega) (by omega) hu' hv'
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0<h) hd
    have := hs.parameters.2.1
    have := ht.parameters.2.1
    exact ⟨by omega,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact of_frame hf hg

end Directions.Corona
