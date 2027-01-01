/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGPlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! Recover the number of directions from labelled pair data.
The parametrization of the point set need not be injective. -/

variable {V W U : Type*}

theorem image_count [DecidableEq W] [DecidableEq U] (s : Finset V)
    (f : V → W) (g : V → U) (h : ∀ i j, f i=f j ↔ g i=g j) :
    (s.image f).card=(s.image g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hm : f i∈s.image f ↔ g i∈s.image g := by
      simp only [mem_image,h]
    rw [image_insert,image_insert]
    by_cases hf : f i∈s.image f
    · rw [insert_eq_of_mem hf,insert_eq_of_mem (hm.mp hf),ih]
    rw [card_insert_of_notMem hf,card_insert_of_notMem (mt hm.mpr hf),ih]

variable [Fintype V]

def pairs (p : V → Point) := univ.filter fun t : V × V => p t.1≠p t.2

theorem indexed (p : V → Point) :
    directions (univ.image p) =
      (pairs p).image (fun t => ComplexGap.slope (p t.1) (p t.2)) := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩
  intro h
  obtain ⟨⟨i,j⟩,ht,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨(p i,p j),mem_offDiag.mpr ⟨mem_image_of_mem p (mem_univ i),
    mem_image_of_mem p (mem_univ j),(mem_filter.mp ht).2⟩,rfl⟩

theorem direction_count (p q : V → Point) (hp : ∀ i j, p i=p j ↔ q i=q j)
    (hs : ∀ a b c d, ComplexGap.slope (p a) (p b)=ComplexGap.slope (p c) (p d) ↔
      ComplexGap.slope (q a) (q b)=ComplexGap.slope (q c) (q d)) :
    (directions (univ.image p)).card=(directions (univ.image q)).card := by
  have he : pairs p=pairs q := by ext; simp only [pairs,mem_filter,ne_eq,hp]
  rw [indexed,indexed,he]
  exact image_count _ _ _ fun _ _ => hs _ _ _ _

theorem slope_eq (a b c d : Point) :
    ComplexGap.slope a b=ComplexGap.slope c d ↔
    (a.2=b.2 ↔ c.2=d.2) ∧ (b.1-a.1)*(c.2-d.2)=(d.1-c.1)*(a.2-b.2) := by
  by_cases h : a.2=b.2 <;> by_cases j : c.2=d.2
  · simp [ComplexGap.slope,h,j]
  · simp [ComplexGap.slope,h,j]
  · simp [ComplexGap.slope,h,j]
  simp [ComplexGap.slope,h,j,div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr j)]

end Directions.Critical.ComplexGap.Transfer
