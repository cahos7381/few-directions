module

public import Lift30.Background.Rigidity.IsleClassify

/-!
# Counting labelled samples, affine orbits and all stabilizers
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
variable (f : Atlas N n m W pool)
include f

theorem Atlas.all_samples (hg : IsPrimitiveRoot g N) :
    samples N n m=(W ×ˢ Brace.group N).image (place g) := by
  ext S
  rw [samples,mem_filter,mem_powersetCard,mem_image]
  constructor
  · rintro ⟨⟨hs,hc⟩,hl⟩
    obtain ⟨A,ha,he⟩ := f.find hg hs hc hl
    obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp he
    exact ⟨(A,F),mem_product.mpr ⟨ha,Brace.member f.pos (subset f.pos hg A)
      (f.large.trans_eq (f.count hg ha).1.symm) hs⟩,rfl⟩
  rintro ⟨⟨A,F⟩,hv,rfl⟩
  obtain ⟨ha,hF⟩ := mem_product.mp hv
  have hh : (grid g A).image F⊆roots N :=
    (image_mono F (subset f.pos hg A)).trans (Brace.maps f.pos hF).subset
  obtain ⟨hc,hd⟩ := f.count hg ha
  refine ⟨⟨hh,(card_image_of_injective _ F.injective).trans hc⟩,?_⟩
  change (lines ((grid g A).image F)).card=m
  rw [card_lines,card_codes_affine,←card_lines,hd]

theorem Atlas.class_set (hg : IsPrimitiveRoot g N) :
    (samples N n m).image affineClass=W.image (fun A => affineClass (grid g A)) := by
  ext X
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨S,hs,rfl⟩
    obtain ⟨hh,he⟩ := mem_filter.mp hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    exact f.find hg hs hc he
  rintro ⟨A,hA,rfl⟩
  obtain ⟨hc,hd⟩ := f.count hg hA
  exact ⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset f.pos hg A,hc⟩,hd⟩,rfl⟩

theorem Atlas.sizes :
    ((samples N n m).image affineClass).card=W.card ∧
      (samples N n m).card=W.card*(2*N) := by
  have hg := Complex.isPrimitiveRoot_exp N f.pos.ne'
  constructor
  · rw [f.class_set hg]
    apply card_image_of_injOn
    intro A ha B hb he
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
    exact (f.rigid hg ha hb hF).2
  rw [f.all_samples hg,card_image_of_injOn,card_product,Brace.size_group f.pos]
  rintro ⟨A,F⟩ ha ⟨B,L⟩ hb he
  exact f.map_inj hg (mem_product.mp ha).1 (mem_product.mp hb).1 he

theorem Atlas.trivial (hs : P.card=n) (hm : (lines P).card=m) (hf : FitsOrder P N)
    (he : P.image F=P) : F=AffineEquiv.refl ℝ ℂ := by
  have hg := Complex.isPrimitiveRoot_exp N f.pos.ne'
  obtain ⟨A,ha,L,rfl⟩ := f.locate hg hs hm hf
  rw [image_image] at he
  have hv : L.trans F=L := congrArg Prod.snd
    (f.map_inj (F:=L.trans F) (L:=L) hg ha ha he)
  ext z
  simpa using congrArg (fun R : PlaneMap => R (L.symm z)) hv

end Turn.Isle

end Directions
