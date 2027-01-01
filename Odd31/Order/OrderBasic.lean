/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemSign

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- Order type up to a single global choice of orientation. Collinear triples
are preserved. In particular this relation is defined without a general
position hypothesis or a marked centre. -/
def SameOrder (P Q : Finset ℂ) : Prop :=
  ∃ (f : P ≃ Q) (k : ℤ), k*k = 1 ∧
    ∀ a b c : P, Atlas.signReal (turn a b c) = k * Atlas.signReal (turn (f a) (f b) (f c))

namespace SameOrder

variable {P Q R : Finset ℂ}

theorem refl (P : Finset ℂ) : SameOrder P P :=
  ⟨Equiv.refl _,1,one_mul _,fun _ _ _ => (one_mul _).symm⟩

theorem symm (h : SameOrder P Q) : SameOrder Q P := by
  obtain ⟨f,k,hk,hf⟩ := h
  refine ⟨f.symm,k,hk,?_⟩
  intro x y z
  rw [hf,←mul_assoc,hk,one_mul,f.apply_symm_apply,f.apply_symm_apply,f.apply_symm_apply]

theorem trans (h : SameOrder P Q) (g : SameOrder Q R) : SameOrder P R := by
  obtain ⟨f,k,hk,hf⟩ := h
  obtain ⟨e,l,hl,he⟩ := g
  refine ⟨f.trans e,k*l,?_,?_⟩
  · rw [mul_mul_mul_comm,hk,hl,mul_one]
  intro x y z
  rw [hf,he,mul_assoc]
  rfl

end SameOrder

def orderSetoid : Setoid (Finset ℂ) :=
  ⟨SameOrder,SameOrder.refl,@SameOrder.symm,@SameOrder.trans⟩

def orderType (P : Finset ℂ) : Quotient orderSetoid := Quotient.mk _ P

theorem orderType_eq {P Q : Finset ℂ} : orderType P = orderType Q ↔ SameOrder P Q :=
  ⟨Quotient.exact (s:=orderSetoid),Quotient.sound (s:=orderSetoid)⟩

namespace OrderTypes

open Atlas

variable {P Q : Finset ℂ}

def orient (a b c : ℂ) : ℤ := signReal (turn a b c)

/-- A signed difference of side counts is squared once per pair.
Square the sum around each vertex before adding over the board. -/
def score (P : Finset ℂ) : ℤ :=
  ∑ a : P, (∑ b : P, (∑ c : P, orient a b c)^2)^2

theorem invariant (h : SameOrder P Q) : score P = score Q := by
  obtain ⟨f,k,hk,hf⟩ := h
  apply Fintype.sum_equiv f
  intro a
  apply congrArg (fun z : ℤ => z^2)
  apply Fintype.sum_equiv f
  intro b
  have he : (∑ c : P, orient a b c) = k * (∑ c : Q, orient (f a) (f b) c) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv f _ _ (hf a b)
  rw [he,mul_pow,show k^2 = 1 by rw [sq,hk],one_mul]

variable {α : Type*} {L : List α} {f g : α → ℂ}

structure Enumerates (L : List α) (f : α → ℂ) (P : Finset ℂ) : Prop where
  image : (L.map f).toFinset = P
  card : L.length = P.card

namespace Enumerates

def equiv (h : Enumerates L f P) : Fin L.length ≃ P :=
  let a : Fin L.length → P := fun i => ⟨f (L.get i),by
    rw [←h.image]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩)⟩
  Equiv.ofBijective a (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_,by simpa using h.card⟩
    rintro ⟨y,hy⟩
    rw [←h.image] at hy
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i,Subtype.ext he⟩)

theorem equiv_apply (h : Enumerates L f P) (i : Fin L.length) :
    (h.equiv i).val = f (L.get i) := rfl

theorem same (h : Enumerates L f P) (k : Enumerates L g Q)
    (he : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, orient (f x) (f y) (f z) = orient (g x) (g y) (g z)) :
    SameOrder P Q := by
  refine ⟨h.equiv.symm.trans k.equiv,1,one_mul _,?_⟩
  intro a b c
  obtain ⟨i,rfl⟩ := h.equiv.surjective a
  obtain ⟨j,rfl⟩ := h.equiv.surjective b
  obtain ⟨l,rfl⟩ := h.equiv.surjective c
  simp only [one_mul,Equiv.trans_apply,Equiv.symm_apply_apply,equiv_apply]
  exact he _ (List.get_mem _ i) _ (List.get_mem _ j) _ (List.get_mem _ l)

theorem sum (h : Enumerates L f P) (g : ℂ → ℤ) :
    (∑ x : P, g x) = (L.map fun x => g (f x)).sum := by
  calc
    _ = ∑ i : Fin L.length, g (f (L.get i)) :=
      (Fintype.sum_equiv h.equiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [←List.sum_ofFn]
      have hm := List.map_ofFn (f:=L.get) (g:=fun x => g (f x))
      rw [List.ofFn_get] at hm
      exact congrArg List.sum hm.symm

end Enumerates

end OrderTypes

end Directions.Critical
