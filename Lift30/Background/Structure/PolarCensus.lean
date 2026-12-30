module

public import Lift30.Background.Structure.PolarRotate

/-!
# Counting affine classes from a cubic-size parameter set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {P : Finset ℂ} {p x y : ℂ} {C n k : ℕ}

open scoped Classical in
def parameters (n k : ℕ) := (raw n).filter fun d =>
  Frame n d.1 d.2.1 d.2.2 ∧ (innerPoints (model n d.1 d.2.1 d.2.2)).card = k

def catalog (n k : ℕ) := (parameters n k).image fun d => model n d.1 d.2.1 d.2.2

def census (n k : ℕ) := ((catalog n k).image signature).card

open scoped Classical in
def atlas (n k : ℕ) := (catalog n k).image affineClass

theorem mem_catalog :
    P ∈ catalog n k ↔ ∃ p x y, (p,x,y) ∈ raw n ∧ Frame n p x y ∧
      (innerPoints (model n p x y)).card = k ∧ model n p x y = P := by
  classical
  simp only [catalog,parameters,mem_image,Prod.exists,mem_filter]
  aesop

theorem census_le (hn : 0 < n) (k : ℕ) : census n k ≤ n^3+n^2 := by
  classical
  exact card_image_le.trans (card_image_le.trans ((card_filter_le ..).trans (raw_size hn)))

theorem atlas_size (n k : ℕ) : (atlas n k).card = census n k := by
  classical
  apply image_size (catalog n k) affineClass signature
  intro P hP Q hQ
  obtain ⟨_,_,_,_,a,_,rfl⟩ := mem_catalog.mp hP
  obtain ⟨_,_,_,_,b,_,rfl⟩ := mem_catalog.mp hQ
  exact classify a.pair b.pair

theorem Frame.present (a : Frame n p x y) (hi : (innerPoints (model n p x y)).card = k) :
    affineClass (model n p x y) ∈ atlas n k := by
  classical
  obtain ⟨c,hc,hh⟩ := a.normalize
  have hn := unit_ne (roots_unit a.pos hc)
  have he := model_turn a.pos hc hn p x y
  apply mem_image.mpr
  refine ⟨_,mem_catalog.mpr ⟨_,_,_,hh,a.turn hc,?_,rfl⟩,?_⟩
  · rwa [←he,card_inner_image]
  rw [←he,affineClass_image]

theorem normal (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hi : 2 ≤ (innerPoints P).card)
    (ha : P.card ≤ C*(P.card-(innerPoints P).card))
    (e : Edge P.card (innerPoints P).card) (hg : General P)
    (hm : (lines P).card = 2*P.card-2) :
    ∃ (F : PlaneMap) (p x y : ℂ), Frame P.card p x y ∧ P.image F = model P.card p x y := by
  obtain ⟨F,h,A,p,a,_,_⟩ := forced hc hn hi ha e hg hm
  have hf := card_image_of_injective P F.injective
  have hu := card_inner_image F P
  have hv := (card_lines_affine F P).trans hm
  have hl := (sevenThreshold_large hc).trans hn
  have b : Scene (P.image F) A p h := ⟨a,by rw [hf];exact e.even,by rw [hu];exact e.odd,
    by rw [hf,hu];exact e.many,by omega⟩
  obtain ⟨x,y,hx,rfl⟩ := b.frame
  rw [←hf,←b.order]
  exact ⟨F,p,x,y,hx,b.eq⟩

theorem census_eq (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (e : Edge n k) :
    multiClasses n k (2*n-2) = ↑(atlas n k) := by
  classical
  ext X
  constructor
  · rintro ⟨P,hg,rfl,rfl,hm,rfl⟩
    obtain ⟨F,p,x,y,b,hb⟩ := normal hc hn hi ha e hg hm
    have hh := b.present (show (innerPoints (model P.card p x y)).card = (innerPoints P).card by
      rw [←hb,card_inner_image])
    rwa [←hb,affineClass_image] at hh
  intro h
  obtain ⟨P,hP,rfl⟩ := mem_image.mp h
  obtain ⟨p,x,y,_,a,hk,rfl⟩ := mem_catalog.mp hP
  exact ⟨_,a.general,a.card,hk,a.directions,rfl⟩

theorem exact (hc : 0 < C) (hn : sevenThreshold C ≤ n) (hi : 2 ≤ k)
    (ha : n ≤ C*(n-k)) (e : Edge n k) :
    (multiClasses n k (2*n-2)).Finite ∧ (multiClasses n k (2*n-2)).ncard = census n k := by
  rw [census_eq hc hn hi ha e,Set.ncard_coe_finset,atlas_size]
  exact ⟨finite_toSet _,rfl⟩

end Polar

end Directions
