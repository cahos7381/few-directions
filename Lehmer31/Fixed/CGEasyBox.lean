/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite boxes of commuting transformations. -/

namespace ComplexGap

namespace Easy

variable {α ι : Type*} [DecidableEq α] {f g : α → α} {n : ℕ}

def tube (f : α → α) (Y : Finset α) : ℕ → Finset α
  | 0 => ∅
  | n+1 => Y ∪ (tube f Y n).image f

theorem tube_contains (f : α → α) (Y : Finset α) (hn : 0<n) : Y ⊆ tube f Y n := by
  cases n with
  | zero => omega
  | succ n => exact subset_union_left

theorem tube_step (f : α → α) (Y : Finset α) (n : ℕ) :
    tube f Y n ⊆ tube f Y (n+1) := by
  induction n with
  | zero => exact empty_subset _
  | succ n ih =>
    simp only [tube]
    exact union_subset_union (Subset.refl _) (image_subset_image ih)

theorem tube_card (f : α → α) (Y : Finset α) (n : ℕ) :
    (tube f Y n).card ≤ n * Y.card := by
  induction n with
  | zero => simp [tube]
  | succ n ih =>
    rw [tube,Nat.succ_mul,add_comm (n*Y.card)]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans ih) _)

theorem tube_boundary (f : α → α) (Y : Finset α) (n : ℕ) :
    n * ((tube f Y n).image f \ tube f Y n).card ≤ (tube f Y n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := tube f Y n
    let B := tube f Y (n+1)
    have hstep : B = Y ∪ A.image f := by rfl
    have hu : B.image f \ B ⊆ (B \ A).image f := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h₁
      refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hy,fun h => h₂ ?_⟩,rfl⟩
      rw [hstep]
      exact mem_union_right _ (mem_image_of_mem _ h)
    have hv : (B.image f \ B).card ≤ (B \ A).card :=
      (card_le_card hu).trans card_image_le
    have hw : n * (B \ A).card ≤ A.card := by
      by_cases hn : 0 < n
      · have hs : B \ A ⊆ A.image f \ A := by
          intro x hx
          obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
          rw [hstep,mem_union] at h₁
          exact mem_sdiff.mpr ⟨h₁.resolve_left (fun h => h₂ (tube_contains f Y hn h)),h₂⟩
        exact (Nat.mul_le_mul_left n (card_le_card hs)).trans ih
      simp [Nat.eq_zero_of_not_pos hn]
    calc
      _ ≤ (n+1) * (B \ A).card := Nat.mul_le_mul_left _ hv
      _ = (B \ A).card + n * (B \ A).card := by rw [Nat.succ_mul,add_comm]
      _ ≤ (B \ A).card + A.card := Nat.add_le_add_left hw _
      _ = _ := card_sdiff_add_card_eq_card (tube_step f Y n)

theorem tube_union (f : α → α) (Y Z : Finset α) (n : ℕ) :
    tube f (Y ∪ Z) n = tube f Y n ∪ tube f Z n := by
  induction n with
  | zero => simp [tube]
  | succ n ih =>
    simp only [tube,ih,image_union]
    ac_rfl

theorem tube_image (h : Function.Commute f g) (Y : Finset α) (n : ℕ) :
    tube f (Y.image g) n = (tube f Y n).image g := by
  have he : f ∘ g = g ∘ f := funext h
  induction n with
  | zero => simp [tube]
  | succ n ih =>
    simp only [tube,image_union,ih,image_image,he]

theorem tube_commute (h : Function.Commute f g) (Y : Finset α) (m n : ℕ) :
    tube f (tube g Y m) n = tube g (tube f Y n) m := by
  induction n with
  | zero =>
    simp only [tube]
    induction m with
    | zero => rfl
    | succ m ih => rw [tube,←ih,image_empty,union_empty]
  | succ n ih =>
    simp only [tube,tube_union,tube_image h.symm,ih]

theorem box_exists (F : ι → α → α) (s : Finset ι) (Y : Finset α) (hn : 0<n)
    (hc : ∀ i∈s, ∀ j∈s, Function.Commute (F i) (F j)) :
    ∃ A : Finset α, Y ⊆ A ∧ A.card ≤ n^s.card * Y.card ∧
      ∀ i∈s, ∃ B : Finset α, A = tube (F i) B n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Y,Subset.refl _,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,hu,hB⟩ := ih (fun k hk l hl =>
      hc k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
    refine ⟨tube (F i) A n,Subset.trans hA (tube_contains _ _ hn),?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (tube_card _ _ _).trans (Nat.mul_le_mul_left _ hu)
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact ⟨A,rfl⟩
    obtain ⟨B,rfl⟩ := hB j h
    exact ⟨tube (F i) B n,tube_commute (hc i (mem_insert_self _ _) j hj) B n n⟩

theorem box (F : ι → ℂ → ℂ) (s : Finset ι) (hn : 2 ≤ n)
    (hc : ∀ i∈s, ∀ j∈s, Function.Commute (F i) (F j)) :
    ∃ A : Finset ℂ, (0:ℂ)∈A ∧ (1:ℂ)∈A ∧ n ≤ A.card ∧ A.card ≤ n^(s.card+1) ∧
      ∀ i∈s, n * (A.image (F i) \ A).card ≤ A.card := by
  let Y : Finset ℂ := (range n).image Nat.cast
  have hy : Y.card = n := by unfold Y;rw [card_image_of_injective _ Nat.cast_injective,card_range]
  obtain ⟨A,hA,hu,hB⟩ := box_exists F s Y (show 0<n by omega) hc
  rw [hy,←pow_succ] at hu
  refine ⟨A,hA (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩),
    hA (mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩),
    hy ▸ card_le_card hA,hu,?_⟩
  intro i hi
  obtain ⟨B,rfl⟩ := hB i hi
  exact tube_boundary _ _ _

end Easy

end ComplexGap

end Directions.Critical
