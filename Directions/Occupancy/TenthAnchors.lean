module

public import Directions.Occupancy.TenthPull

/-!
# Determination by two triples with at most one common vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

variable {D : Finset ℝ} {P S O X : Finset ℂ} {p : ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

theorem apart (a : Scene S P D) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (h : i+2 ≤ j) : 5 ≤ (a.tri i ∪ a.tri j).card := by
  have hx : a.g.v (j+1) ∉ a.tri i := by
    simp only [tri,mem_insert,mem_singleton]
    exact not_or.mpr ⟨(a.g.ne (by omega : i < j+1) (by omega)).symm,not_or.mpr
      ⟨(a.g.ne (by omega : i+1 < j+1) (by omega)).symm,(a.g.ne (by omega : i+2 < j+1) (by omega)).symm⟩⟩
  have hy : a.g.v (j+2) ∉ insert (a.g.v (j+1)) (a.tri i) := by
    simp only [tri,mem_insert,mem_singleton]
    exact not_or.mpr ⟨(a.g.ne (by omega : j+1 < j+2) hj).symm,not_or.mpr
      ⟨(a.g.ne (by omega : i < j+2) hj).symm,not_or.mpr
       ⟨(a.g.ne (by omega : i+1 < j+2) hj).symm,(a.g.ne (by omega : i+2 < j+2) hj).symm⟩⟩⟩
  have hs : insert (a.g.v (j+2)) (insert (a.g.v (j+1)) (a.tri i)) ⊆ a.tri i ∪ a.tri j :=
    insert_subset (mem_union_right _ (by simp [tri]))
      (insert_subset (mem_union_right _ (by simp [tri])) subset_union_left)
  have ht := card_le_card hs
  rwa [card_insert_of_notMem hy,card_insert_of_notMem hx,a.tri_card hi] at ht

theorem distinct_triples (a : Scene S P D) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (h : i+2 ≤ j ∨ j+2 ≤ i) : 5 ≤ (a.tri i ∪ a.tri j).card :=
  h.elim (a.apart hi hj) (fun h => by rw [union_comm];exact a.apart hj hi h)

theorem extends_zero (hu : u ≠ 0) (hg : General X) (hc : 5 ≤ X.card)
    (hz : ∀ p ∈ X, eval p z = 0) (he : ∀ p ∈ X, eval p u = 0)
    (hp : eval p u = 0) : eval p z = 0 := by
  by_contra hh
  have := limit hg hz (Subset.refl _) (on_conic.mpr ⟨u,hu,fun y hy =>
    (mem_insert.mp hy).elim (fun hy => hy ▸ hp) (fun hy => he _ hy)⟩) hh
  omega

def support (a : Scene S P D) (I : Finset ℕ) (z : Coeff) :=
  I.filter fun j => ∀ p ∈ a.tri j, eval p z = 0

def touch (a : Scene S P D) (I : Finset ℕ) (z : Coeff) :=
  I.filter fun j => ∃ p ∈ a.tri j, eval p z = 0

theorem touching (a : Scene S P D) (hi : ∀ i ∈ I, i+2 < S.card)
    (hz : z ≠ 0) (hg : ¬General (locus P z)) : (a.touch I z).card ≤ 12 := by
  let T := fun j => I.filter fun i => eval (a.g.v (i+j)) z = 0
  have hs : a.touch I z ⊆ T 0 ∪ T 1 ∪ T 2 := by
    intro i h
    obtain ⟨hi,p,hp,hz⟩ := mem_filter.mp h
    simp only [tri,mem_insert,mem_singleton] at hp
    simp only [T,mem_union,mem_filter,hi,true_and,add_zero]
    rcases hp with rfl|rfl|rfl <;> tauto
  have ht := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (le_refl _)))
  have h₀ := a.bad_at hi (by decide : 0 ≤ 2) hz hg
  have h₁ := a.bad_at hi (by decide : 1 ≤ 2) hz hg
  have h₂ := a.bad_at hi (by decide : 2 ≤ 2) hz hg
  unfold T at ht
  omega

end Scene

end Views

end Directions
