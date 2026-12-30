/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.ProjectionTurn

/-!
# Counting visits to the two ends of each exchange
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Projection

open Wiring

variable {P : Finset ℂ} {x y : ℂ} {i j k a : ℤ}

def index (P : Finset ℂ) (x y : ℂ) := (moment P x y:ℤ) - first P

def locate (P : Finset ℂ) (p : ℂ × ℂ) :=
  (index P p.1 p.2,spot P (moment P p.1 p.2) p.1)

def labels (P : Finset ℂ) := Ico (0:ℤ) (count P:ℤ)

def box (P : Finset ℂ) := labels P ×ˢ sites P

def Touch (P : Finset ℂ) (j a : ℤ) :=
  ∃ i k, Swap P j i k ∧ rank P j i = a

def Site (P : Finset ℂ) (j a : ℤ) :=
  ∃ i k, Swap P j i k ∧ rank P j i = a ∧ rank P j k = a+1

def touches (P : Finset ℂ) := (box P).filter fun w => Touch P w.1 w.2

def crossings (P : Finset ℂ) := (box P).filter fun w => Site P w.1 w.2

@[simp] theorem mem_labels : j ∈ labels P ↔ valid P j := mem_Ico

@[simp] theorem labels_card (P : Finset ℂ) : (labels P).card = count P := by
  rw [labels,Int.card_Ico]
  omega

@[simp] theorem box_card (P : Finset ℂ) : (box P).card = count P * P.card := by
  rw [box,card_product,labels_card,sites_card]

theorem mem_box : (j,a) ∈ box P ↔ valid P j ∧ live P a := by
  simp only [box,mem_product,mem_labels,mem_sites]

theorem touch_mem (hp : Clean P) (h : Touch P j a) : (j,a) ∈ box P := by
  obtain ⟨i,k,hs,rfl⟩ := h
  exact mem_box.mpr ⟨swap_valid hs,rank_live hp j (swap_live hp hs).1⟩

theorem site_mem (hp : Clean P) (h : Site P j a) : (j,a) ∈ crossings P := by
  apply mem_filter.mpr
  refine ⟨touch_mem hp ?_,h⟩
  obtain ⟨i,k,hs,he,_⟩ := h
  exact ⟨i,k,hs,he⟩

theorem index_spec (hp : Clean P) (h : (x,y) ∈ pairs P) :
    valid P (index P x y) ∧ Event P (column P (index P x y)) x y := by
  obtain ⟨hx,hy,hn,hh⟩ := (pair_iff hp).mp h
  obtain ⟨j,hj,he⟩ := inside hx hy hn hh
  have he' : index P x y = j := by
    rw [index,he.at_tick,column_eq hj]
    have := hj.1
    omega
  rw [he']
  exact ⟨hj,he⟩

theorem locate_mem (hp : Clean P) {p : ℂ × ℂ} (h : p ∈ pairs P) :
    locate P p ∈ touches P := by
  obtain ⟨hj,he⟩ := index_spec hp h
  have hs : Swap P (index P p.1 p.2) (spot P (first P) p.1) (spot P (first P) p.2) :=
    swap_of_edge hp hj (place_live hp _ he.fst) (place_live hp _ he.snd)
      (by rwa [point_place hp he.fst,point_place hp he.snd])
  have ht : Touch P (index P p.1 p.2) (spot P (moment P p.1 p.2) p.1) :=
    ⟨_,_,hs,by rw [rank_place hp he.fst,he.at_tick]⟩
  exact mem_filter.mpr ⟨touch_mem hp ht,ht⟩

theorem locate_inj (hp : Clean P) : Set.InjOn (locate P) ↑(pairs P) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ h' heq
  obtain ⟨_,he⟩ := index_spec hp h
  obtain ⟨_,hf⟩ := index_spec hp h'
  change locate P (x,y) = locate P (u,v) at heq
  simp only [locate,Prod.mk.injEq] at heq
  rw [← heq.1] at hf
  have hx : x = u := hp.place_inj _ he.fst hf.fst (by
    simpa only [he.at_tick,hf.at_tick] using heq.2)
  subst u
  exact Prod.ext rfl (hp.unique he hf)

theorem touches_le (hp : Clean P) : (touches P).card ≤ (pairs P).card := by
  apply le_trans _ (card_image_le (f:=locate P) (s:=pairs P))
  apply card_le_card
  rintro ⟨j,a⟩ h
  obtain ⟨i,k,hs,rfl⟩ := (show Touch P j a from (mem_filter.mp h).2)
  obtain ⟨hi,hk⟩ := swap_live hp hs
  have he := swap_edge hp hs
  have hm : (point P i,point P k) ∈ pairs P := (pair_iff hp).mpr
    ⟨he.fst,he.snd,he.ne,by rw [← edge_time (swap_valid hs) he]; exact bounded ..⟩
  refine mem_image.mpr ⟨_,hm,?_⟩
  simp only [locate,index,he.at_tick,rank_eq hi,Prod.mk.injEq,and_true]
  rw [column_eq (swap_valid hs)]
  have := (swap_valid hs).1
  omega

theorem touches_card (hp : Clean P) : (touches P).card = (pairs P).card :=
  (touches_le hp).antisymm (card_le_card_of_injOn _ (fun _ h => locate_mem hp h) (locate_inj hp))

end Directions.BandGap.Lift.Rank.Projection
