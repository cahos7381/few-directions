/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderBasic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! A score is a complete invariant on a finite list once all collisions
have checked order-type witnesses. -/

variable {L : List (Finset ℂ)} {U : List ℤ} {P Q : Finset ℂ} {i j : ℕ}

def board (L : List (Finset ℂ)) (i : ℕ) : Finset ℂ := L[i]?.getD ∅

def ties (U : List ℤ) : List (ℕ × ℕ) :=
  U.zipIdx.flatMap fun p =>
    (U.zipIdx.filter fun q => decide (p.2 < q.2) && p.1 == q.1).map fun q => (p.2,q.2)

theorem tie_mem (hi : L[i]? = some P) (hj : L[j]? = some Q) (hl : i < j)
    (he : score P = score Q) : (i,j) ∈ ties (L.map score) := by
  have ha : (score P,i) ∈ (L.map score).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_map,hi];rfl)
  have hb : (score Q,j) ∈ (L.map score).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_map,hj];rfl)
  exact List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨hb,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hl,beq_iff_eq.mpr he⟩⟩,rfl⟩⟩

def Distinguished (L : List (Finset ℂ)) : Prop :=
  ∀ P ∈ L, ∀ Q ∈ L, score P = score Q → SameOrder P Q

theorem distinguished (ht : L.map score = U)
    (hh : ∀ p ∈ ties U, SameOrder (board L p.1) (board L p.2)) : Distinguished L := by
  subst U
  intro P hp Q hq he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  rcases lt_trichotomy i j with h|h|h
  · have hx := hh (i,j) (tie_mem hi hj h he)
    simpa only [board,hi,hj,Option.getD_some] using hx
  · subst i
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    exact SameOrder.refl _
  have hx := hh (j,i) (tie_mem hj hi h he.symm)
  simpa only [board,hi,hj,Option.getD_some] using hx.symm

def value : Quotient orderSetoid → ℤ :=
  Quotient.lift score (fun _ _ h => invariant h)

theorem count (h : Distinguished L) :
    (L.map orderType).toFinset.card = (L.map score).toFinset.card := by
  have hi : Set.InjOn value (↑(L.map orderType).toFinset) := by
    intro p hp q hq he
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact orderType_eq.mpr (h P hP Q hQ he)
  rw [←Finset.card_image_of_injOn hi,←List.toFinset_map,List.map_map]
  rfl

end OrderTypes

end Directions.Critical
