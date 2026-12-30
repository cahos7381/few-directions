module

public import Lift30.Background.Results.JamisonModuli

/-!
# Restricted sums of integer vertex indices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}

def sums (A : Finset ℕ) := A.offDiag.image (fun t => t.1+t.2)

theorem mem_sums : n∈sums A ↔ ∃ i∈A, ∃ j∈A, i≠j ∧ i+j=n := by
  simp only [sums,mem_image,mem_offDiag,Prod.exists,and_assoc]
  grind

theorem sum_mem (hi : i∈A) (hj : j∈A) (hne : i≠j) : i+j∈sums A :=
  mem_sums.mpr ⟨_,hi,_,hj,hne,rfl⟩

theorem sums_insert (hb : b∉A) :
    sums (insert b A)=sums A ∪ A.image (b+·) := by
  ext n
  rw [mem_sums,mem_union,mem_sums,mem_image]
  constructor
  · rintro ⟨i,hi,j,hj,hn,rfl⟩
    rcases mem_insert.mp hi with rfl|hx <;> rcases mem_insert.mp hj with rfl|hy
    · exact (hn rfl).elim
    · exact .inr ⟨_,hy,rfl⟩
    · exact .inr ⟨_,hx,add_comm ..⟩
    exact .inl ⟨_,hx,_,hy,hn,rfl⟩
  rintro (⟨i,hi,j,hj,hn,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨_,mem_insert_of_mem hi,_,mem_insert_of_mem hj,hn,rfl⟩
  exact ⟨_,mem_insert_self ..,_,mem_insert_of_mem hi,fun h => hb (h.symm ▸ hi),rfl⟩

theorem sums_step (hb : b∉A) (he : ∀ i∈A, ∀ j∈A, ∀ k∈A, b+i≠j+k) :
    (sums (insert b A)).card=(sums A).card+A.card := by
  have hd : Disjoint (sums A) (A.image (b+·)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,k,hk,-,hl⟩ := mem_sums.mp ht
    exact he _ hi _ hj _ hk hl.symm
  rw [sums_insert hb,card_union_of_disjoint hd,card_image_of_injective _ (add_right_injective b)]

theorem interval (ha : 2≤a) : sums (range a)=Icc 1 (2*a-3) := by
  ext n
  rw [mem_sums,mem_Icc]
  constructor
  · rintro ⟨i,hi,j,hj,hn,rfl⟩
    rw [mem_range] at hi hj
    omega
  rintro ⟨hl,hh⟩
  by_cases hn : n<a
  · exact ⟨0,mem_range.mpr (by omega),n,mem_range.mpr hn,by omega,by omega⟩
  exact ⟨n-(a-1),mem_range.mpr (by omega),a-1,mem_range.mpr (by omega),by omega,by omega⟩

theorem first_row (ha : 2≤a) (hb : a≤b) (hc : b≤2*a-2) :
    (sums (insert b (range a))).card=b+a-1 := by
  have he : sums (insert b (range a))=Icc 1 (b+a-1) := by
    rw [sums_insert (by simp [hb]),interval ha]
    ext n
    rw [mem_union,mem_Icc,mem_image,mem_Icc]
    constructor
    · rintro (h|⟨i,hi,rfl⟩)
      · omega
      rw [mem_range] at hi
      omega
    intro h
    by_cases hn : n<b
    · exact .inl (by omega)
    exact .inr ⟨n-b,mem_range.mpr (by omega),by omega⟩
  rw [he,Nat.card_Icc]
  omega

end Turn.Run

end Directions
