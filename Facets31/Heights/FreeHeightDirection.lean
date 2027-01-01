/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightChords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

/-! Nonhorizontal directions counted by unordered cross-row pairs. -/

def DistinctCross (T : Finset Point) : Prop :=
  ∀ x∈T, ∀ y∈T, ∀ z∈T, ∀ w∈T, x.2≠y.2 → z.2≠w.2 →
    ComplexGap.slope x y=ComplexGap.slope z w → (x=z ∧ y=w) ∨ (x=w ∧ y=z)

def cross (T : Finset Point) := (T ×ˢ T).filter fun a => a.1.2≠a.2.2

def chord (a : Point × Point) := ComplexGap.slope a.1 a.2

variable {T : Finset Point} {x y : Point} {s : Option ℂ}

theorem mem_cross : (x,y)∈cross T ↔ x∈T ∧ y∈T ∧ x.2≠y.2 := by
  simp [cross,and_assoc]

theorem cross_direction : (cross T).image chord=(directions T).erase none := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy,hn⟩ := mem_cross.mp h
    refine mem_erase.mpr ⟨by simp [chord,ComplexGap.slope,hn],?_⟩
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun he => hn (congrArg Prod.snd he)⟩,rfl⟩
  intro hs
  obtain ⟨hn,h'⟩ := mem_erase.mp hs
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp h'
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
  refine mem_image.mpr ⟨(x,y),mem_cross.mpr ⟨hx,hy,?_⟩,rfl⟩
  exact fun he => hn (by simp [ComplexGap.slope,he])

theorem cross_count (T : Finset Point) :
    (cross T).card = ∑ s∈(directions T).erase none,
      ((cross T).filter fun a => chord a=s).card :=
  card_eq_sum_card_fiberwise (f:=chord) (fun _ h => cross_direction ▸ mem_image_of_mem _ h)

theorem fiber (hs : s∈(directions T).erase none) :
    let Y := (cross T).filter fun a => chord a=s
    2≤Y.card ∧ (DistinctCross T → Y.card=2) := by
  rw [←cross_direction] at hs
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hs
  obtain ⟨hx,hy,hn⟩ := mem_cross.mp h
  have hm : (x,y)≠(y,x) := fun he => hn (congrArg Prod.snd (Prod.mk.inj he).1)
  let Y := (cross T).filter fun a => chord a=chord (x,y)
  have hh : {(x,y),(y,x)}⊆Y := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact mem_filter.mpr ⟨h,rfl⟩
    rw [mem_singleton.mp hp]
    exact mem_filter.mpr ⟨mem_cross.mpr ⟨hy,hx,hn.symm⟩,slope_symm y x⟩
  refine ⟨(card_pair hm).symm.le.trans (card_le_card hh),fun ht => ?_⟩
  have hu : Y⊆{(x,y),(y,x)} := by
    rintro ⟨z,w⟩ hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨hz,hw,he⟩ := mem_cross.mp h₁
    rcases ht _ hz _ hw _ hx _ hy he hn h₂ with ⟨h₃,h₄⟩|⟨h₃,h₄⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext h₃ h₄))
    exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h₃ h₄))
  exact (congrArg Finset.card (Subset.antisymm hu hh)).trans (card_pair hm)

theorem nonhorizontal (T : Finset Point) :
    2*((directions T).erase none).card≤(cross T).card ∧
      (DistinctCross T → 2*((directions T).erase none).card=(cross T).card) := by
  have he : 2*((directions T).erase none).card=∑ _s∈(directions T).erase none, (2:ℕ) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  rw [he,cross_count]
  exact ⟨sum_le_sum fun _ hs => (fiber hs).1,fun ht =>
    sum_congr rfl fun _ hs => ((fiber hs).2 ht).symm⟩

end Heights

end Directions.Critical.ComplexGap.Levels.Free
