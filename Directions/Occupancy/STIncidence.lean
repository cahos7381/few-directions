module

public import Directions.Occupancy.STCross

/-!
# A parameterized Szemerédi–Trotter inequality for real points and lines
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

variable {P L : Finset ℂ} {l p : ℂ} {k : ℕ}

def hits (P L : Finset ℂ) := (L ×ˢ P).filter fun t => Hit t.1 t.2

def inc (P L : Finset ℂ) := (hits P L).card

theorem hits_iff : (l,p) ∈ hits P L ↔ l ∈ L ∧ p ∈ P ∧ Hit l p := by
  simp [hits,and_assoc]

theorem dual (P L : Finset ℂ) : inc P L = inc L P := by
  have sub (A B : Finset ℂ) : inc A B ≤ inc B A := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨l,p⟩ hp
      obtain ⟨hl,hp,hh⟩ := hits_iff.mp hp
      exact hits_iff.mpr ⟨hp,hl,hit_comm.mp hh⟩
    exact Prod.swap_injective.injOn
  exact le_antisymm (sub ..) (sub ..)

theorem sum_lines (P L : Finset ℂ) : inc P L = ∑ l ∈ L, (P.filter (Hit l)).card := by
  unfold inc hits
  have h {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then (1:ℕ) else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  simp only [h,sum_product]

theorem sum_points (P L : Finset ℂ) : inc P L = ∑ p ∈ P, (L.filter (fun l => Hit l p)).card := by
  rw [dual,sum_lines]
  apply sum_congr rfl
  intro p _
  congr 1
  ext l
  simp only [mem_filter,hit_comm (l := p) (p := l)]

def Last (P : Finset ℂ) (l p : ℂ) := ∀ x ∈ P, Hit l x → x.re ≤ p.re

theorem next (hp : p ∈ P) (hl : Hit l p) (hx : ¬ Last P l p) :
    ∃ e, Proper P e ∧ e.l = l ∧ e.a = p := by
  unfold Last at hx
  push Not at hx
  let R := P.filter fun x => Hit l x ∧ p.re < x.re
  obtain ⟨x,hx,hh⟩ := hx
  obtain ⟨y,hy,hm⟩ := exists_min_image R Complex.re ⟨x,mem_filter.mpr ⟨hx,hh⟩⟩
  obtain ⟨hy,h₁,h₂⟩ := mem_filter.mp hy
  refine ⟨⟨l,p,y⟩,⟨hp,hy,hl,h₁,h₂,?_⟩,rfl,rfl⟩
  exact fun x hx hu h => hm _ (mem_filter.mpr ⟨hx,hu,h⟩)

theorem edge_list (P L : Finset ℂ) :
    ∃ E : Finset Seg, (∀ e ∈ E, Proper P e) ∧ (∀ e ∈ E, e.l ∈ L) ∧ inc P L ≤ E.card+L.card := by
  classical
  let R := (hits P L).filter fun t => Last P t.1 t.2
  let T := (hits P L).filter fun t => ¬ Last P t.1 t.2
  have he : R.card+T.card = inc P L := card_filter_add_card_filter_not ..
  have hr : R.card ≤ L.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨l,p⟩ h
      exact (hits_iff.mp (mem_filter.mp h).1).1
    rintro ⟨l,p⟩ h ⟨m,q⟩ h' hx
    change l = m at hx
    subst m
    obtain ⟨hp,hl⟩ := mem_filter.mp h
    obtain ⟨hq,hm⟩ := mem_filter.mp h'
    obtain ⟨_,hp,h₁⟩ := hits_iff.mp hp
    obtain ⟨_,hq,h₂⟩ := hits_iff.mp hq
    exact Prod.ext rfl (hit_ext h₁ h₂ (le_antisymm (hm p hp h₁) (hl q hq h₂)))
  have hs : ∀ t ∈ T, ∃ e, Proper P e ∧ e.l = t.1 ∧ e.a = t.2 := by
    rintro ⟨l,p⟩ h
    obtain ⟨h,ht⟩ := mem_filter.mp h
    obtain ⟨_,hp,hl⟩ := hits_iff.mp h
    exact next hp hl ht
  let : Nonempty Seg := ⟨⟨0,0,0⟩⟩
  choose! f hf using hs
  have hi : Set.InjOn f ↑T := by
    intro x hx y hy h
    apply Prod.ext
    · rw [←(hf x hx).2.1,←(hf y hy).2.1,h]
    rw [←(hf x hx).2.2,←(hf y hy).2.2,h]
  refine ⟨T.image f,?_,?_,by rw [card_image_of_injOn hi]; omega⟩
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact (hf _ ht).1
  intro e he
  obtain ⟨⟨l,p⟩,ht,rfl⟩ := mem_image.mp he
  rw [(hf _ ht).2.1]
  exact (hits_iff.mp (mem_filter.mp ht).1).1

theorem incidence (P L : Finset ℂ) (hk : 0 < k) :
    k^2 * inc P L ≤ k^2*L.card + 3*k^3*P.card + L.card^2 := by
  obtain ⟨E,hp,hl,he⟩ := edge_list P L
  have h := Nat.mul_le_mul_left (k^2) he
  rw [mul_add] at h
  have := crossing hk hp hl
  omega

theorem incidence_dual (P L : Finset ℂ) (hk : 0 < k) :
    k^2 * inc P L ≤ k^2*P.card + 3*k^3*L.card + P.card^2 := by
  rw [dual]
  exact incidence L P hk

end ST

end Directions
