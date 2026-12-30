module

public import Lift30.Background.Structure.Bands28Three

/-!
# Two forbidden sums in a short interval

The unused last index pairs every occupied position with an unoccupied
one. A second missing position on either side makes the occupied ranks
consecutive at equality. No finite order for the geometric step is assumed.
-/

@[expose] public section

noncomputable section
open Finset

namespace Directions.Bands

open scoped Classical

variable {A : Finset ℕ} {i j k r L : ℕ}

/-- Mirror in the missing residue, written without modular subtraction. -/
def mirror (L r i : ℕ) : ℕ := if i < r then r-1-i else r+L-i

structure Gap (A : Finset ℕ) (L r : ℕ) : Prop where
  base : r∈A
  short : ∀ i∈A, i<L
  avoids : ∀ i∈A, ∀ j∈A, i+j+1≠r ∧ i+j≠r+L

def Wider (A : Finset ℕ) (L r : ℕ) : Prop :=
  ∀ i∈A, ∀ j∈A, i+j+2≠r ∧ i+j≠r+L+1

theorem mirror_bound (hr : r<L) (hi : i≤L) : mirror L r i ≤ L := by
  unfold mirror
  split <;> omega

theorem mirror_twice (hr : r<L) (hi : i≤L) : mirror L r (mirror L r i)=i := by
  unfold mirror
  split_ifs <;> omega

namespace Gap

variable (g : Gap A L r)
include g

theorem out (hi : i∈A) : mirror L r i ∉ A := by
  intro ht
  have his := g.short i hi
  have := g.avoids i hi _ ht
  unfold mirror at this
  split at this <;> omega

theorem paired : A ∪ A.image (mirror L r) ⊆ range (L+1) ∧
    (A ∪ A.image (mirror L r)).card=2*A.card := by
  have hr := g.short _ g.base
  have hi : Set.InjOn (mirror L r) (A : Set ℕ) := by
    intro x hx y hy he
    have := congrArg (mirror L r) he
    rwa [mirror_twice hr (g.short x hx).le,mirror_twice hr (g.short y hy).le] at this
  have hd : Disjoint A (A.image (mirror L r)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact g.out hi hx
  refine ⟨?_,by rw [card_union_of_disjoint hd,card_image_of_injOn hi,two_mul]⟩
  intro z hz
  rw [mem_range]
  rcases mem_union.mp hz with h|h
  · exact (g.short z h).trans (Nat.lt_succ_self _)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact Nat.lt_succ_of_le (mirror_bound hr (g.short i hi).le)

theorem limit : 2*A.card≤L+1 := by
  rw [←g.paired.2]
  exact (card_le_card g.paired.1).trans_eq (card_range _)

theorem either (hc : L+1≤2*A.card) (hi : i≤L) :
    i∈A ∨ mirror L r i∈A := by
  have h := eq_of_subset_of_card_le g.paired.1 (by rw [card_range,g.paired.2];exact hc)
  rcases mem_union.mp (h.symm.subset (mem_range.mpr (Nat.lt_succ_of_le hi))) with hx|hx
  · exact .inl hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rw [mirror_twice (g.short _ g.base) (g.short j hj).le]
  exact .inr hj

theorem toward (hc : L+1≤2*A.card) (hw : Wider A L r) (hi : i∈A) :
    (i < r → i+1∈A) ∧ (r < i → i-1∈A) := by
  have hr := g.short _ g.base
  have ha := g.short _ hi
  constructor
  · intro h
    by_cases he : i+1=r
    · rw [he];exact g.base
    apply (g.either hc (i:=i+1) (by omega)).resolve_right
    intro ht
    have := (hw i hi _ ht).1
    unfold mirror at this
    split at this <;> omega
  intro h
  apply (g.either hc (i:=i-1) (by omega)).resolve_right
  intro ht
  have := (hw i hi _ ht).2
  unfold mirror at this
  split at this <;> omega

theorem between (hc : L+1≤2*A.card) (hw : Wider A L r) {u v : ℕ}
    (hu : u∈A) (hv : v∈A) (h₁ : u ≤ i) (h₂ : i ≤ v) : i∈A := by
  by_cases h : i≤r
  · clear hv h₂
    induction i, h₁ using Nat.le_induction with
    | base => exact hu
    | succ i hi ih => exact (g.toward hc hw (ih (by omega))).1 (by omega)
  clear hu h₁
  induction h₂ using Nat.decreasingInduction with
  | self => exact hv
  | of_succ i hi ih => exact (g.toward hc hw (ih (by omega))).2 (by omega)

theorem consecutive (hc : L+1≤2*A.card) (hw : Wider A L r) :
    ∃ b, b∈A ∧ A=Ico b (b+A.card) := by
  have h : A.Nonempty := ⟨r,g.base⟩
  let b := A.min' h
  let c := A.max' h
  have hb : b∈A := min'_mem _ h
  have ht : c∈A := max'_mem _ h
  have hbc : b≤c := min'_le A c ht
  have he : A=Ico b (c+1) := by
    ext i
    rw [mem_Ico]
    refine ⟨fun hi => ⟨min'_le A i hi,Nat.lt_succ_of_le (le_max' _ _ hi)⟩,?_⟩
    rintro ⟨hi,hj⟩
    exact g.between hc hw hb ht hi (Nat.le_of_lt_succ hj)
  have hl : A.card=c+1-b := by rw [he,Nat.card_Ico]
  exact ⟨b,hb,he.trans (by rw [show b+A.card=c+1 by omega])⟩

end Gap
end Directions.Bands
