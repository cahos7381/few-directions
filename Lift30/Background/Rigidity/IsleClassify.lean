module

public import Lift30.Background.Rigidity.IsleNormalize

/-!
# Unique coordinates of every affine polygon in a certified list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
def samples (N n m : ℕ) : Finset (Finset ℂ) :=
  (powersetCard n (roots N)).filter fun S => (lines S).card=m

def place (g : ℂ) (p : Finset ℕ × PlaneMap) := (grid g p.1).image p.2

variable (f : Atlas N n m W pool)
include f

theorem Atlas.locate (hg : IsPrimitiveRoot g N) (hs : P.card=n)
    (hm : (lines P).card=m) (hf : FitsOrder P N) : ∃ A∈W, ∃ F : PlaneMap, (grid g A).image F=P := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨A,ha,he⟩ := f.find hg hL (by rw [card_image_of_injective _ L.injective,hs])
    (by rw [card_lines,card_codes_affine,←card_lines,hm])
  rw [affineClass_image,affineClass_eq_iff] at he
  exact ⟨A,ha,he⟩

theorem Atlas.map_inj (hg : IsPrimitiveRoot g N) (ha : A∈W) (hb : B∈W)
    (he : (grid g A).image F=(grid g B).image L) : (A,F)=(B,L) := by
  have he' : (grid g A).image (F.trans L.symm)=grid g B := by
    change (grid g A).image (L.symm ∘ F)=_
    rw [←image_image,he,image_affine_symm]
  obtain ⟨hh,rfl⟩ := f.rigid hg ha hb he'
  have : F=L := by
    ext z
    exact L.symm.injective (by simpa using congrArg (fun T : PlaneMap => T z) hh)
  rw [this]

theorem Atlas.classify (hg : IsPrimitiveRoot g N) :
    P.card=n ∧ (lines P).card=m ∧ FitsOrder P N ↔
      ∃! p : Finset ℕ × PlaneMap, p.1∈W ∧ place g p=P := by
  constructor
  · rintro ⟨hc,hm,hf⟩
    obtain ⟨A,ha,F,rfl⟩ := f.locate hg hc hm hf
    refine ⟨(A,F),⟨ha,rfl⟩,?_⟩
    rintro ⟨B,L⟩ ⟨hb,he⟩
    exact f.map_inj hg hb ha he
  rintro ⟨⟨A,F⟩,⟨ha,rfl⟩,-⟩
  obtain ⟨hc,hd⟩ := f.count hg ha
  refine ⟨?_,?_,F.symm,?_⟩
  · exact (card_image_of_injective _ F.injective).trans hc
  · change (lines ((grid g A).image F)).card=m
    rw [card_lines,card_codes_affine,←card_lines,hd]
  simpa [place,image_affine_symm] using subset f.pos hg A

end Turn.Isle

end Directions
