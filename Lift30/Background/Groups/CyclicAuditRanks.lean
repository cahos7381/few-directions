module

public import Lift30.Background.Groups.CyclicAuditDebit

/-!
# Rank restrictions after choosing a minimum-sum rotation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

def rank (C : Finset ℕ) (i : ℕ) := (C.filter fun j => j< i).card
def top (C : Finset ℕ) (i : ℕ) := C.filter fun j => i≤j
def Balanced (N : ℕ) (C : Finset ℕ) := ∀ i∈C, C.card*i≤N*rank C i

theorem rank_le (C : Finset ℕ) (i : ℕ) : rank C i≤ i := by
  have h : (C.filter fun j => j< i)⊆range i := fun _ hv => mem_range.mpr (mem_filter.mp hv).2
  simpa [rank] using card_le_card h

theorem rank_hit (h : j∈C) : rank C (j+1)=rank C j+1 := by
  have hh : (C.filter fun i => i<j+1)=insert j (C.filter fun i => i<j) := by
    ext i
    simp only [mem_filter,mem_insert]
    by_cases he : i=j
    · subst i; simp [h]
    have : i<j+1 ↔ i<j := by omega
    simp [he,this]
  rw [rank,hh,card_insert_of_notMem (by simp)];rfl

theorem rank_miss (h : j∉C) : rank C (j+1)=rank C j := by
  unfold rank
  congr 1
  ext i
  rw [mem_filter,mem_filter]
  by_cases he : i=j
  · simp [he,h]
  exact and_congr_right (fun _ => by omega)

theorem top_hit (h : j∈C) : top C j=insert j (top C (j+1)) := by
  ext i
  simp only [top,mem_filter,mem_insert]
  by_cases he : i=j
  · subst i; simp [h]
  have : j≤ i ↔ j+1≤ i := by omega
  simp [this,he]

theorem top_miss (h : j∉C) : top C j=top C (j+1) := by
  ext i
  simp only [top,mem_filter]
  by_cases he : i=j
  · simp [he,h]
  exact and_congr_right (fun _ => by omega)

end Turn.Mask

end Directions
