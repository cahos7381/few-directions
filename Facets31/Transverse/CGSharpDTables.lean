/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDRealBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Finite additive transport of the full exterior and the common
escape predicate. It suffices to be injective on finitely many sites. -/

open scoped Pointwise

namespace Tables

variable {K K' : Type*} [Field K] [Field K'] [DecidableEq K] [DecidableEq K']
  {A B : Finset K} {q : K} {r : K'} {f : K → K'}

def hull (A : Finset K) (q : K) (B : Finset K) := A.image (q*·) ∪ (A+B)

def joint (A : Finset K) (q : K) (B : Finset K) := (hull A q B).card-A.card

def missed (A : Finset K) (q : K) (B : Finset K) :=
  A.filter fun x => ∃ b∈B, q*x+b∉A

def sites (A : Finset K) (q : K) (B : Finset K) :=
  (A ∪ hull A q B) ∪ (A.image (q*·)+B)

theorem hull_map (A : Finset K) (B : Finset K)
    (ha : ∀ x y, f (x+y)=f x+f y) (hm : ∀ x, f (q*x)=r*f x) :
    (hull A q B).image f=hull (A.image f) r (B.image f) := by
  have he : (A+B).image f=A.image f+B.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
      exact Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,(ha x y).symm⟩
    intro hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,ha _ _⟩
  rw [hull,hull,image_union,he,image_image,image_image]
  simp [Function.comp_def,hm]

theorem missed_map (ha : ∀ x y, f (x+y)=f x+f y) (hm : ∀ x, f (q*x)=r*f x)
    (hi : Set.InjOn f ↑(sites A q B)) :
    (missed A q B).image f=missed (A.image f) r (B.image f) := by
  rw [missed,missed,filter_image]
  apply congrArg (image f)
  apply filter_congr
  intro x hx
  have hu (b : K) (hb : b∈B) : q*x+b∈A ↔ r*f x+f b∈A.image f := by
    rw [←hm,←ha]
    constructor
    · exact mem_image_of_mem _
    intro hu
    obtain ⟨y,hy,he⟩ := mem_image.mp hu
    have hv : y=q*x+b := hi (mem_union_left _ (mem_union_left _ hy))
      (mem_union_right _ (Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hx,b,hb,rfl⟩)) he
    exact hv ▸ hy
  constructor
  · rintro ⟨b,hb,hh⟩
    exact ⟨_,mem_image_of_mem _ hb,mt (hu b hb).mpr hh⟩
  rintro ⟨c,hc,hh⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  exact ⟨b,hb,mt (hu b hb).mp hh⟩

theorem transport (ha : ∀ x y, f (x+y)=f x+f y) (hm : ∀ x, f (q*x)=r*f x)
    (hi : Set.InjOn f ↑(sites A q B)) :
    (A.image f).card=A.card ∧ joint (A.image f) r (B.image f)=joint A q B ∧
      (missed (A.image f) r (B.image f)).card=(missed A q B).card := by
  have h₀ : Set.InjOn f ↑A := hi.mono (fun _ hx => mem_union_left _ (mem_union_left _ hx))
  have h₁ : Set.InjOn f ↑(hull A q B) :=
    hi.mono (fun _ hx => mem_union_left _ (mem_union_right _ hx))
  have h₂ : Set.InjOn f ↑(missed A q B) := h₀.mono (fun _ hx => (mem_filter.mp hx).1)
  rw [joint,joint,←hull_map A B ha hm,←missed_map ha hm hi,
    card_image_of_injOn h₀,card_image_of_injOn h₁,card_image_of_injOn h₂]
  exact ⟨rfl,rfl,rfl⟩

end Tables

end Directions.Critical.ComplexGap.SharpD
