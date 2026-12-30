/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoCarry
public import Frontier.Flows.DuoMixed

/-!
# Choosing a dense orientation of a two-velocity exchange graph
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands _root_.Directions.BandGap.Lift.Duo

variable {P : Flow Ω} {ω : Ω} {N R J T H q C : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}
  {x y u v : ℤ} {X Y I : Finset ℤ} {E : Finset (ℤ × ℤ)} {A : Finset ℝ}


theorem two_values (h : ¬P.Three ω) :
    ∃ a b : ℝ, a ≠ b ∧ ∀ i, P.speed ω i = a ∨ P.speed ω i = b := by
  by_cases hy : ∃ i, P.speed ω i ≠ P.speed ω 0
  · obtain ⟨i,hi⟩ := hy
    refine ⟨_,_,hi,?_⟩
    intro j
    by_contra! he
    exact h ⟨i,0,j,hi,he.1.symm,he.2.symm⟩
  push Not at hy
  exact ⟨P.speed ω 0,P.speed ω 0 + 1,by linarith,fun i => Or.inl (hy i)⟩

theorem choose_side {W X Y : Finset ℤ}
    (hE : E ⊆ (E ∩ X ×ˢ Y ∪ E ∩ Y ×ˢ X) ∪ ((W \ I) ×ˢ W ∪ W ×ˢ (W \ I)))
    (hc : W.card ≤ 3*(C+1)*T) (hi : 4*q*(3*(C+1))*(W \ I).card < T)
    (hm : T^2 ≤ q*E.card) :
    T^2 ≤ 4*q*(E ∩ X ×ˢ Y).card ∨ T^2 ≤ 4*q*(E ∩ Y ×ˢ X).card := by
  have hh := ((card_le_card hE).trans (card_union_le ..)).trans
    (Nat.add_le_add (card_union_le ..) (card_union_le ..))
  rw [card_product,card_product,mul_comm W.card] at hh
  have hu : 2*q*((W \ I).card*W.card + (W \ I).card*W.card) < T^2 := by
    calc
      _ = 4*q*(W \ I).card*W.card := by ring
      _ ≤ 4*q*(W \ I).card*(3*(C+1)*T) := Nat.mul_le_mul_left _ hc
      _ = 4*q*(3*(C+1))*(W \ I).card * T := by ring
      _ < T*T := Nat.mul_lt_mul_of_pos_right hi (Nat.zero_lt_of_lt hi)
      _ = T^2 := by ring
  have ht := Nat.mul_le_mul_left (2*q) hh
  rw [mul_add,mul_add,mul_assoc 2 q E.card,
    mul_assoc 2 q (E ∩ X ×ˢ Y).card,mul_assoc 2 q (E ∩ Y ×ˢ X).card] at ht
  rw [mul_assoc 4 q,mul_assoc 4 q]
  omega

theorem select_sides {a b : ℝ} {d : ℕ}
    (hab : a ≠ b) (ha : ∀ i, P.speed ω i = a ∨ P.speed ω i = b)
    (hi : I ⊆ Tail.axis ((C+1)*T))
    (hc : 4*q*(3*(C+1))*(Tail.axis ((C+1)*T) \ I).card < T)
    (ht : ∀ i ∈ I, ∀ j ∈ I, |a-b| ≤ |P.speed ω i-P.speed ω j| →
      P.contact ω i j ∈ Tail.axis (d*T))
    (hE : E ⊆ P.exchanges ω ((C+1)*T) T) (hm : T^2 ≤ q*E.card) :
    ∃ (X Y : Finset ℤ) (r s : ℝ), I = X ∪ Y ∧ (∀ x ∈ X, P.speed ω x=r) ∧
      (∀ y ∈ Y, P.speed ω y=s) ∧ X ×ˢ Y ⊆ P.exchanges ω ((C+1)*T) (d*T) ∧
      T^2 ≤ 4*q*(E ∩ X ×ˢ Y).card := by
  let X := I.filter fun i => P.speed ω i=a
  let Y := I.filter fun i => P.speed ω i=b
  let W := Tail.axis ((C+1)*T)
  have hx : ∀ x ∈ X, P.speed ω x=a := fun _ h => (mem_filter.mp h).2
  have hy : ∀ y ∈ Y, P.speed ω y=b := fun _ h => (mem_filter.mp h).2
  have hr : I = X ∪ Y := by
    ext i
    simp only [X,Y,mem_union,mem_filter]
    have := ha i
    tauto
  have hxy : X ×ˢ Y ⊆ P.exchanges ω ((C+1)*T) (d*T) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi',hj'⟩ := mem_product.mp h
    obtain ⟨hi',ha'⟩ := mem_filter.mp hi'
    obtain ⟨hj',hb'⟩ := mem_filter.mp hj'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi hi',hi hj'⟩,ha'.trans_ne (hab.trans_eq hb'.symm),
      ht _ hi' _ hj' (by rw [ha',hb'])⟩
  have hyx : Y ×ˢ X ⊆ P.exchanges ω ((C+1)*T) (d*T) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi',hj'⟩ := mem_product.mp h
    obtain ⟨hi',ha'⟩ := mem_filter.mp hi'
    obtain ⟨hj',hb'⟩ := mem_filter.mp hj'
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi hi',hi hj'⟩,ha'.trans_ne (hab.symm.trans_eq hb'.symm),
      ht _ hi' _ hj' (by rw [ha',hb',abs_sub_comm])⟩
  have hv : E ⊆ (E ∩ X ×ˢ Y ∪ E ∩ Y ×ˢ X) ∪ ((W \ I) ×ˢ W ∪ W ×ˢ (W \ I)) := by
    rintro ⟨i,j⟩ hp
    obtain ⟨h,hne,_⟩ := mem_filter.mp (hE hp)
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    by_cases h₃ : i ∈ I
    · by_cases h₄ : j ∈ I
      · rw [hr,mem_union] at h₃ h₄
        apply mem_union_left
        rcases h₃ with h₃|h₃ <;> rcases h₄ with h₄|h₄
        · exact False.elim (hne ((hx _ h₃).trans (hx _ h₄).symm))
        · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_product.mpr ⟨h₃,h₄⟩⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_product.mpr ⟨h₃,h₄⟩⟩)
        exact False.elim (hne ((hy _ h₃).trans (hy _ h₄).symm))
      exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨h₁,mem_sdiff.mpr ⟨h₂,h₄⟩⟩))
    exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨h₁,h₃⟩,h₂⟩))
  have hw : W.card ≤ 3*(C+1)*T := by
    have h₀ := Nat.zero_lt_of_lt hc
    have h₁ : T ≤ (C+1)*T := by rw [add_mul,one_mul];omega
    unfold W
    rw [Tail.size_axis,mul_assoc]
    omega
  rcases choose_side hv hw hc hm with h|h
  · exact ⟨X,Y,a,b,hr,hx,hy,hxy,h⟩
  exact ⟨Y,X,b,a,hr.trans (union_comm _ _),hy,hx,hyx,h⟩

end Flow

end Directions.BandGap.Lift.Rank.Wild
