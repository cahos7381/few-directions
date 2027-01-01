/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderMorph

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Atlas Directions.Critical.System

variable {P Q R : Finset ℂ} {g : ℂ → ℂ} {x y z : ℂ}

theorem ChordOrder.refl (P : Finset ℂ) : ChordOrder P P :=
  ⟨Equiv.refl _,1,one_mul _,fun _ _ _ _ => (one_mul _).symm⟩

theorem ChordOrder.symm (h : ChordOrder P Q) : ChordOrder Q P := by
  obtain ⟨f,k,hk,hf⟩ := h
  refine ⟨f.symm,k,hk,?_⟩
  intro a b c d
  rw [hf,←mul_assoc,hk,one_mul]
  simp only [Equiv.apply_symm_apply]

theorem ChordOrder.trans (h : ChordOrder P Q) (h' : ChordOrder Q R) : ChordOrder P R := by
  obtain ⟨f,k,hk,hf⟩ := h
  obtain ⟨e,l,hl,he⟩ := h'
  refine ⟨f.trans e,k*l,?_,?_⟩
  · rw [mul_mul_mul_comm,hk,hl,mul_one]
  intro a b c d
  rw [hf,he,mul_assoc]
  rfl

theorem ParallelOrder.refl (P : Finset ℂ) : ParallelOrder P P :=
  (ChordOrder.refl P).parallel

theorem ParallelOrder.symm (h : ParallelOrder P Q) : ParallelOrder Q P := by
  obtain ⟨f,k,hk,hf,hp⟩ := h
  refine ⟨f.symm,k,hk,?_,?_⟩
  · intro a b c
    rw [hf,←mul_assoc,hk,one_mul]
    simp only [Equiv.apply_symm_apply]
  intro a b c d
  simpa only [Equiv.apply_symm_apply] using (hp (f.symm a) (f.symm b) (f.symm c) (f.symm d)).symm

theorem ParallelOrder.trans (h : ParallelOrder P Q) (h' : ParallelOrder Q R) :
    ParallelOrder P R := by
  obtain ⟨f,k,hk,hf,hp⟩ := h
  obtain ⟨e,l,hl,he,hq⟩ := h'
  refine ⟨f.trans e,k*l,?_,?_,fun a b c d => (hp a b c d).trans (hq ..)⟩
  · rw [mul_mul_mul_comm,hk,hl,mul_one]
  intro a b c
  rw [hf,he,mul_assoc]
  rfl

def parallelSetoid : Setoid (Finset ℂ) :=
  ⟨ParallelOrder,ParallelOrder.refl,@ParallelOrder.symm,@ParallelOrder.trans⟩

def chordSetoid : Setoid (Finset ℂ) :=
  ⟨ChordOrder,ChordOrder.refl,@ChordOrder.symm,@ChordOrder.trans⟩

def parallelType (P : Finset ℂ) : Quotient parallelSetoid := Quotient.mk _ P
def chordType (P : Finset ℂ) : Quotient chordSetoid := Quotient.mk _ P

theorem parallelType_eq : parallelType P = parallelType Q ↔ ParallelOrder P Q :=
  ⟨Quotient.exact (s:=parallelSetoid),Quotient.sound (s:=parallelSetoid)⟩

theorem chordType_eq : chordType P = chordType Q ↔ ChordOrder P Q :=
  ⟨Quotient.exact (s:=chordSetoid),Quotient.sound (s:=chordSetoid)⟩

namespace OrderTypes

def Keeps (P : Finset ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    det (b-a) (d-c) = 0 ↔ det (g b-g a) (g d-g c) = 0

theorem oriented_of_parallel (h : ParallelOrder P Q) : ∃ g, Oriented P Q g ∧ Keeps P g := by
  obtain ⟨f,k,hk,hf,hp⟩ := h
  let g (x : ℂ) := if hx : x ∈ P then (f ⟨x,hx⟩).val else 0
  have he (x : ℂ) (hx : x ∈ P) : g x = (f ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨g,⟨?_,?_,k,hk,?_⟩,?_⟩
  · intro x hx y hy hh
    rw [he x hx,he y hy] at hh
    exact congrArg Subtype.val (f.injective (Subtype.ext hh))
  · ext y
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      rw [he _ hx]
      exact (f ⟨x,hx⟩).property
    intro hy
    obtain ⟨⟨x,hx⟩,h⟩ := f.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x,hx,(he _ hx).trans (congrArg Subtype.val h)⟩
  · intro x hx y hy z hz
    rw [he _ hx,he _ hy,he _ hz]
    exact hf ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
  intro x hx y hy z hz w hw
  rw [he _ hx,he _ hy,he _ hz,he _ hw]
  exact hp ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨w,hw⟩

structure Centered (P Q : Finset ℂ) (g : ℂ → ℂ) : Prop where
  orient : Oriented P Q g
  origin : 0 ∈ P
  fixed : g 0 = 0

theorem centered (hp : Critical P) (ha : Balanced P 0) (hb : Balanced Q 0) (h : SameOrder P Q) :
    ∃ g, Centered P Q g := by
  obtain ⟨g,hg⟩ := oriented_of_same h
  exact ⟨g,hg,ha.mem,hg.center hp ha hb⟩

theorem centered_parallel (hp : Critical P) (ha : Balanced P 0) (hb : Balanced Q 0)
    (h : ParallelOrder P Q) : ∃ g, Centered P Q g ∧ Keeps P g := by
  obtain ⟨g,hg,hf⟩ := oriented_of_parallel h
  exact ⟨g,⟨hg,ha.mem,hg.center hp ha hb⟩,hf⟩

namespace Centered

theorem ne (h : Centered P Q g) (hx : x ∈ P) : g x ≠ 0 ↔ x ≠ 0 := by
  simpa only [h.fixed] using h.orient.1.ne_iff hx h.origin

theorem radial (h : Centered P Q g) (hx : x ∈ P) (hy : y ∈ P) :
    det x y = 0 ↔ det (g x) (g y) = 0 := by
  simpa only [turn,h.fixed,sub_zero] using h.orient.zero h.origin hx hy

theorem general (h : Centered P Q g) (hg : General (Q.erase 0)) : General (P.erase 0) :=
  h.orient.gerase h.origin (by rw [h.fixed];exact hg)

theorem pair (h : Centered P Q g) (hx : x ∈ P) (hy : y ∈ P) :
    g x = g y ↔ x=y := ⟨h.orient.1 hx hy,congrArg g⟩

end Centered

end OrderTypes

end Directions.Critical
