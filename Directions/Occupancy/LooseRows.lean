module

public import Directions.Occupancy.LooseClean
public import Directions.Occupancy.ViewMajority

/-!
# Protecting all three anchors against reducible curves
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {R : Finset ℝ} {P S O A : Finset ℂ} {i j k b : ℕ} {I : Finset ℕ} {p : ℂ}

namespace Scene

variable (a : Scene S P R) {B : ℕ → Finset ℂ} {q r : Coeff}

def tri (i : ℕ) := ({a.g.v i,a.g.v (i+1),a.g.v (i+2)} : Finset ℂ)

theorem tri_sub (hi : i+2 < S.card) : a.tri i ⊆ S := by
  intro x hx
  simp only [tri,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> exact a.g.mem _ (by omega)

theorem tri_card (hi : i+2 < S.card) : (a.tri i).card = 3 := by
  have hx := a.g.ne (by omega : i < i+1) (by omega)
  have hy := a.g.ne (by omega : i < i+2) hi
  have hz := a.g.ne (by omega : i+1 < i+2) hi
  simp [tri,hx,hy,hz]

def allowed (i : ℕ) (q : Coeff) :=
  eval (a.g.v i) q ≠ 0 ∧ (¬General (locus P q) → ∀ x ∈ a.tri i, eval x q ≠ 0)

def protectedRows (I : Finset ℕ) (q : Coeff) := I.filter fun i => a.allowed i q

def Safe (I : Finset ℕ) (B : ℕ → Finset ℂ) (b : ℕ) :=
  ∀ i ∈ I, ∀ q : Coeff, q ≠ 0 → (∀ x ∈ a.tri i, eval x q = 0) → (locus (B i) q).card ≤ b

theorem bad_at (hI : ∀ i ∈ I, i+2 < S.card) (hj : j ≤ 2)
    (hq : q ≠ 0) (hg : ¬General (locus P q)) :
    (I.filter fun i => eval (a.g.v (i+j)) q = 0).card ≤ 4 := by
  let J := I.filter fun i => eval (a.g.v (i+j)) q = 0
  let f := fun i => a.g.v (i+j)
  have ht (i) (hi : i ∈ J) : i+j < S.card := by
    have := hI _ (mem_filter.mp hi).1
    omega
  have hin : Set.InjOn f ↑J := by
    intro i hi k hk he
    exact Nat.add_right_cancel (a.g.inject (mem_range.mpr (ht _ hi)) (mem_range.mpr (ht _ hk)) he)
  have hs : J.image f ⊆ S := image_subset_iff.mpr (fun i hi => a.g.mem _ (ht i hi))
  rw [←card_image_of_injOn hin]
  apply Loose.four (a.sep.mono (coe_subset.mpr (locus_subset P q)))
    (fun _ hx => (mem_filter.mp hx).2) hq hg (a.g.gen.mono hs)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

theorem allowance (hI : ∀ i ∈ I, i+2 < S.card) (hn : 20 ≤ I.card)
    (hq : q ≠ 0) (h : I.card-4 ≤ 2*(a.avoid I q).card) :
    I.card-4 ≤ 2*(a.protectedRows I q).card := by
  by_cases hg : General (locus P q)
  · simpa [protectedRows,allowed,avoid,hg] using h
  let T := fun j => I.filter fun i => eval (a.g.v (i+j)) q = 0
  have hs : I \ a.protectedRows I q ⊆ T 0 ∪ T 1 ∪ T 2 := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
    simp only [protectedRows,allowed,mem_filter,hi,true_and,hg,not_false_eq_true,
      true_implies,tri,forall_mem_insert,mem_singleton,forall_eq] at hu
    simp only [T,mem_filter,mem_union,hi,true_and,add_zero]
    tauto
  have ht := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) (le_refl _)))
  have h₀ := a.bad_at hI (by decide : 0 ≤ 2) hq hg
  have h₁ := a.bad_at hI (by decide : 1 ≤ 2) hq hg
  have h₂ := a.bad_at hI (by decide : 2 ≤ 2) hq hg
  have : I.card ≤ (I \ a.protectedRows I q).card + (a.protectedRows I q).card := card_le_card_sdiff_add_card
  unfold T at ht
  omega

end Scene

namespace Scene

variable (a : Scene S P R)

def Popular (I : Finset ℕ) (r : Coeff) :=
    r ≠ 0 ∧ General (locus P r) ∧ I.card-4 > 2*(a.avoid I r).card

theorem control (hI : ∀ i ∈ I, i+2 < S.card) (hn : 20 ≤ I.card)
    (hb : b ≤ P.card)
    (hm : ∀ q : Coeff, a.Popular I q → b ≤ P.card-(locus P q).card) :
    ∃ O ⊆ P, b ≤ O.card ∧ a.Free I O := by
  by_cases hf : a.Free I P
  · exact ⟨P,Subset.refl _,hb,hf⟩
  unfold Free at hf
  push Not at hf
  obtain ⟨r,hr,_,h⟩ := hf
  have hg : General (locus P r) := by
    by_contra h'
    have hc := a.bad_at hI (by decide : 0 ≤ 2) hr h'
    have he := card_filter_add_card_filter_not (s := I) (fun i => eval (a.g.v i) r = 0)
    simp only [avoid, ne_eq] at h
    simp only [add_zero] at hc
    omega
  refine ⟨P \ locus P r,sdiff_subset,by rw [card_sdiff_of_subset (locus_subset ..)]; exact hm _ ⟨hr,hg,h⟩,?_⟩
  rintro q hq ⟨p,hp⟩
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact a.unique hI hq h hp' (fun he => hn (mem_filter.mpr ⟨hp,he⟩))

end Scene

end Views

end Directions
