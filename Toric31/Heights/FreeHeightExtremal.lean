/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightDirection

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! A sharp upper bound at any fixed height profile. -/

def multiplicity (T : Finset Point) (y : ℂ) := (T.filter fun p => p.2=y).card

def sameRow (T : Finset Point) := (T ×ˢ T).filter fun p => p.1.2=p.2.2

theorem row_fiber (T : Finset Point) (y : ℂ) :
    (sameRow T).filter (fun a => a.1.2=y) =
      (T.filter fun x => x.2=y) ×ˢ (T.filter fun x => x.2=y) := by
  ext ⟨x,z⟩
  simp only [sameRow,mem_filter,mem_product]
  grind

theorem row_count (T : Finset Point) :
    (sameRow T).card=∑ y∈T.image Prod.snd, (multiplicity T y)^2 := by
  have h : Set.MapsTo (fun a : Point × Point => a.1.2) ↑(sameRow T) ↑(T.image Prod.snd) :=
    fun _ hx => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun y _ => ?_
  rw [row_fiber,card_product,multiplicity,pow_two]

theorem pair_count (T : Finset Point) :
    (cross T).card+(∑ y∈T.image Prod.snd, (multiplicity T y)^2)=T.card^2 := by
  rw [←row_count,add_comm,sameRow,cross,card_filter_add_card_filter_not,card_product,pow_two]

theorem upper (T : Finset Point) :
    2*((directions T).erase none).card+(∑ y∈T.image Prod.snd, (multiplicity T y)^2)≤T.card^2 :=
  (Nat.add_le_add_right (nonhorizontal T).1 _).trans_eq (pair_count T)

theorem exact_count {T : Finset Point} (h : DistinctCross T) :
    2*((directions T).erase none).card+(∑ y∈T.image Prod.snd, (multiplicity T y)^2)=T.card^2 := by
  rw [(nonhorizontal T).2 h,pair_count]

theorem horizontal_iff (T : Finset Point) :
    none∈directions T ↔ (T.image Prod.snd).card<T.card := by
  rw [lt_iff_le_and_ne,and_iff_right card_image_le,Ne,card_image_iff]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    change ComplexGap.slope x y=none at he
    have hh : x.2=y.2 := by simpa [ComplexGap.slope] using he
    exact fun hi => hn (hi hx hy hh)
  intro h
  by_contra hn
  apply h
  intro x hx y hy he
  by_contra hxy
  exact hn (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,by simp [ComplexGap.slope,he]⟩)

theorem maximal {T U : Finset Point} (h : DistinctCross T)
    (hc : U.card=T.card) (hy : U.image Prod.snd=T.image Prod.snd)
    (hm : ∀ y∈T.image Prod.snd, multiplicity U y=multiplicity T y) :
    (directions U).card≤(directions T).card := by
  have hs := upper U
  rw [hy,hc,sum_congr rfl (fun y h => congrArg (·^2) (hm y h))] at hs
  have ht := exact_count h
  have hu : none∈directions U ↔ none∈directions T := by rw [horizontal_iff,horizontal_iff,hc,hy]
  by_cases h₀ : none∈directions T
  · have h₁ := card_erase_add_one h₀
    have h₂ := card_erase_add_one (hu.mpr h₀)
    omega
  rw [erase_eq_of_notMem h₀] at ht
  rw [erase_eq_of_notMem (mt hu.mp h₀)] at hs
  omega

end Heights

end Directions.Critical.ComplexGap.Levels.Free
