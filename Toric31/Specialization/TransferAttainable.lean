/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Specialization.TransferBoard
public import Profile31.Fibres.FibreMin

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Transfer

/-! All attainable direction counts transfer simultaneously at
each fixed size, including baselines of size zero or one. -/

open Fibres

variable {J R I : Type*} [CommRing R] [Fintype I] [Fintype J]

theorem enumerate {k : ℕ} {A : Finset ℂ} (h : A.card=k) :
    ∃ x : Fin k → ℂ, univ.image x=A := by
  let e := equivFinOfCardEq h
  refine ⟨fun i => (e.symm i).val,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (e.symm i).property
  intro hz
  exact mem_image.mpr ⟨e ⟨z,hz⟩,mem_univ _,by simp⟩

structure Replay (T U : Finset Point) (A B : Finset ℂ) : Prop where
  card : A.card=B.card
  zero : 0∈A ↔ 0∈B
  one : 1∈A ↔ 1∈B
  counts : (directions (scene A T)).card=(directions (scene B U)).card

variable {φ ψ : R →+* ℂ} {X Y : J → R} {k : ℕ} {mark : Bool}
  {T U : Finset Point} {A B : Finset ℂ}

theorem Replay.price (h : Replay T U A B) : excess A T=excess B U := by
  rw [excess,excess,h.counts,h.card]

theorem Replay.eligible_iff (h : Replay T U A B) :
    eligible mark k A ↔ eligible mark k B := by
  rw [eligible,eligible,h.card,h.zero,h.one]

theorem Agrees.replay {x y : I → ℂ} (h : Agrees (board I X Y) φ ψ x y) :
    Replay (template φ X Y) (template ψ X Y) (univ.image x) (univ.image y) :=
  ⟨h.card,h.zero,h.one,h.direction_card⟩

theorem Compatible.replay (h : Compatible (board (Fin k) X Y) φ ψ) (hA : A.card=k) :
    ∃ B, Replay (template φ X Y) (template ψ X Y) A B := by
  obtain ⟨x,rfl⟩ := enumerate hA
  obtain ⟨y,hy⟩ := h.copy x
  exact ⟨_,hy.replay⟩

def attainable (T : Finset Point) (k : ℕ) (mark : Bool) :=
  {e : ℕ | ∃ A : Finset ℂ, eligible mark k A ∧ excess A T=e}

theorem Compatible.subset (h : Compatible (board (Fin k) X Y) φ ψ) (mark : Bool) :
    attainable (template φ X Y) k mark ⊆ attainable (template ψ X Y) k mark := by
  rintro e ⟨A,ha,rfl⟩
  obtain ⟨B,hb⟩ := h.replay ha.1
  exact ⟨B,hb.eligible_iff.mp ha,hb.price.symm⟩

theorem Compatible.attainable_eq (h : Compatible (board (Fin k) X Y) φ ψ) (mark : Bool) :
    attainable (template φ X Y) k mark=attainable (template ψ X Y) k mark :=
  Set.Subset.antisymm (h.subset mark) (h.symm.subset mark)

theorem Compatible.price_eq (h : Compatible (board (Fin k) X Y) φ ψ) (mark : Bool) :
    leastExcess (template φ X Y) k mark=leastExcess (template ψ X Y) k mark :=
  congrArg sInf (h.attainable_eq mark)

end Directions.Critical.ComplexGap.Transfer
