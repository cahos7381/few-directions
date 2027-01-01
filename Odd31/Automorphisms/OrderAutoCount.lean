/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Orientations on permutations. A fixed centre and one further point
allow us to count permutations by the possible images of the latter. -/

def permutations (P : Finset ℂ) (k : ℤ) : Finset (Equiv.Perm P) :=
  Finset.univ.filter fun f => k*k=1 ∧
    ∀ a b c : P, orient a b c = k * orient (f a) (f b) (f c)

def count (P : Finset ℂ) (k : ℤ) : ℕ := (permutations P k).card

def Rigid (P : Finset ℂ) : Prop :=
  ∀ ⦃k : ℤ⦄ ⦃f : ℂ → ℂ⦄, Signed P P f k →
    ∃ F : PlaneMap, ∀ x ∈ P, f x=F x

structure Profile (P : Finset ℂ) (r s : ℕ) : Prop where
  rigid : Rigid P
  rotations : count P 1=r
  reflections : count P (-1)=s

structure Answer (P : Finset ℂ) (a : ℂ) (k : ℤ) (D : Finset ℂ) : Prop where
  upper : ∀ ⦃f : ℂ → ℂ⦄, Signed P P f k → f a ∈ D
  lower : ∀ y ∈ D, ∃ F : PlaneMap, Signed P P F k ∧ F a=y

variable {P Q D : Finset ℂ} {k l : ℤ} {a b : ℂ} {e : Equiv.Perm P} {f : ℂ → ℂ}
  {r s : ℕ}

theorem mem_permutations :
    e ∈ permutations P k ↔ k*k=1 ∧
      ∀ a b c : P, orient a b c = k * orient (e a) (e b) (e c) := by
  simp only [permutations,mem_filter,mem_univ,true_and]

def read (e : Equiv.Perm P) (x : ℂ) : ℂ := if hx : x ∈ P then e ⟨x,hx⟩ else 0

theorem read_apply (e : Equiv.Perm P) (hx : a ∈ P) : read e a=e ⟨a,hx⟩ := by
  rw [read,dite_eq_left hx]

theorem of_permutation (h : e ∈ permutations P k) : Signed P P (read e) k := by
  obtain ⟨hk,hs⟩ := mem_permutations.mp h
  refine ⟨?_,?_,hk,?_⟩
  · intro x hx y hy he
    rw [read_apply e hx,read_apply e hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [read_apply e hx]
      exact (e ⟨x,hx⟩).property
    intro hy
    obtain ⟨x,he⟩ := e.surjective ⟨y,hy⟩
    exact mem_image.mpr ⟨x,x.property,(read_apply e x.property).trans (congrArg Subtype.val he)⟩
  intro x hx y hy z hz
  rw [read_apply e hx,read_apply e hy,read_apply e hz]
  exact hs ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩

def Signed.permutation (h : Signed P P f k) : Equiv.Perm P :=
  Equiv.ofBijective (fun x : P => (⟨f x,h.maps x.property⟩ : P)) (by
    apply Finite.injective_iff_bijective.mp
    intro x y he
    exact Subtype.ext (h.injects x.property y.property (congrArg Subtype.val he)))

theorem Signed.permutation_mem (h : Signed P P f k) : h.permutation ∈ permutations P k :=
  mem_permutations.mpr ⟨h.unit,fun x y z => h.triple _ x.property _ y.property _ z.property⟩

theorem count_same (h : SameOrder P Q) (k : ℤ) : count P k = count Q k := by
  suffices hh : ∀ {P Q : Finset ℂ}, SameOrder P Q → count P k ≤ count Q k from
    le_antisymm (hh h) (hh h.symm)
  intro P Q h
  obtain ⟨f,l,hl,hf⟩ := h
  let g (e : Equiv.Perm P) : Equiv.Perm Q := (f.symm.trans e).trans f
  apply Finset.card_le_card_of_injOn g
  · intro e he
    obtain ⟨hk,hs⟩ := mem_permutations.mp he
    refine mem_permutations.mpr ⟨hk,?_⟩
    intro a b c
    obtain ⟨a,rfl⟩ := f.surjective a
    obtain ⟨b,rfl⟩ := f.surjective b
    obtain ⟨c,rfl⟩ := f.surjective c
    simp only [g,Equiv.trans_apply,Equiv.symm_apply_apply]
    have ht := hs a b c
    unfold orient at *
    rw [hf,hf (e a)] at ht
    rw [mul_left_comm] at ht
    exact mul_left_cancel₀ (show l ≠ 0 by rintro rfl;contradiction) ht
  intro e₁ _ e₂ _ he
  ext a
  have ht := congrArg (fun u : Equiv.Perm Q => u (f a)) he
  simp only [g,Equiv.trans_apply,Equiv.symm_apply_apply] at ht
  exact congrArg Subtype.val (f.injective ht)

theorem Answer.extends (h : Answer P a k D) (hc : Critical P) (hb : Balanced P 0)
    (ha : a ∈ P) (hn : a ≠ 0) (hf : Signed P P f k) :
    ∃ F : PlaneMap, ∀ x ∈ P, f x=F x := by
  obtain ⟨F,hF,he⟩ := h.lower _ (h.upper hf)
  have hz := (hf.oriented.center hc hb hb).trans (hF.oriented.center hc hb hb).symm
  exact ⟨F,fun _ hx => hf.unique hF hc hb.mem ha hn.symm hz he.symm hx⟩

theorem Answer.card (h : Answer P a k D) (hc : Critical P) (hb : Balanced P 0)
    (ha : a ∈ P) (hn : a ≠ 0) : count P k = D.card := by
  let g (e : Equiv.Perm P) : ℂ := e ⟨a,ha⟩
  have hi : Set.InjOn g ↑(permutations P k) := by
    intro e he d hd heq
    have hf := of_permutation he
    have hj := of_permutation hd
    have hz := (hf.oriented.center hc hb hb).trans (hj.oriented.center hc hb hb).symm
    ext x
    have ht := hf.unique hj hc hb.mem ha hn.symm hz ((read_apply e ha).trans
      (heq.trans (read_apply d ha).symm)) x.property
    simpa only [read_apply e x.property,read_apply d x.property] using ht
  have hs : (permutations P k).image g = D := by
    ext y
    constructor
    · intro hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      have hu := h.upper (of_permutation he)
      rwa [read_apply e ha] at hu
    intro hy
    obtain ⟨F,hF,rfl⟩ := h.lower _ hy
    exact mem_image.mpr ⟨_,hF.permutation_mem,rfl⟩
  rw [count,←hs,card_image_of_injOn hi]

theorem profile_of_answers (hc : Critical P) (hb : Balanced P 0)
    (ha : a ∈ P) (hn : a ≠ 0) {D E : Finset ℂ}
    (hd : Answer P a 1 D) (he : Answer P a (-1) E) : Profile P D.card E.card := by
  refine ⟨?_,hd.card hc hb ha hn,he.card hc hb ha hn⟩
  intro k f h
  rcases units h.unit with rfl|rfl
  · exact hd.extends hc hb ha hn h
  exact he.extends hc hb ha hn h

end Symmetry

end Directions.Critical
