module

public import Directions.NearMinimum.WireJoin

/-!
# Counting the unoccupied directions at a point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

def holes (P : Finset ℂ) (i : ℕ) := P.filter fun p => ¬active P i p

theorem active_card (hP : Regular P) (hp : p∈P) (hm : (slopeSet P).card≤m) :
    ((range m).filter fun i => active P i p).card+1=P.card := by
  let f := tick P p
  have hi : Set.InjOn f ↑(P.erase p) := by
    intro x hx y hy he
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    exact hP.unique (i:=f y) ⟨hp,hx,hx'.symm,he⟩ ⟨hp,hy,hy'.symm,rfl⟩
  have hh : (range m).filter (fun i => active P i p)=(P.erase p).image f := by
    ext i
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨-,x,hx⟩
      exact ⟨x,mem_erase.mpr ⟨hx.ne.symm,hx.snd⟩,hx.at_tick⟩
    rintro ⟨x,hx,rfl⟩
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    have he : Edge P (f x) p x := ⟨hp,hx,hx'.symm,rfl⟩
    exact ⟨mem_range.mpr (he.bound.trans_le hm),x,he⟩
  rw [hh,card_image_of_injOn hi,card_erase_add_one hp]

theorem holes_count (hP : Regular P) (hm : (slopeSet P).card≤P.card+k) :
    (∑ i∈range (P.card+k), (holes P i).card)=P.card*(k+1) := by
  simp only [holes,card_filter]
  rw [sum_comm,←smul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro p hp
  have h := card_filter_add_card_filter_not (s:=range (P.card+k)) (fun i => active P i p)
  rw [card_range] at h
  rw [←card_filter]
  have := active_card hP hp hm
  omega

def cold (P : Finset ℂ) (s : ℕ) := P.filter fun p => ¬busy P s p

theorem cold_le (P : Finset ℂ) (s : ℕ) :
    (cold P s).card≤∑ i∈range 9, (holes P (s+i)).card := by
  apply le_trans _ (card_biUnion_le (t:=fun i => holes P (s+i)))
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  unfold busy at he
  push Not at he
  obtain ⟨i,hi,he⟩ := he
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,he⟩⟩

theorem slide (f : ℕ → ℕ) (hi : n+i≤m) :
    (∑ s∈range n, f (s+i)) ≤ ∑ s∈range m, f s := by
  rw [←sum_image (g:=fun s => s+i) (s:=range n) (f:=f)
    (fun _ _ _ _ => Nat.add_right_cancel)]
  exact sum_le_sum_of_subset (image_subset_iff.mpr fun s hs =>
    mem_range.mpr ((Nat.add_lt_add_right (mem_range.mp hs) i).trans_le hi))

end Wiring

end Directions
