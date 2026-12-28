module

public import Directions.Reduction.MiddleSame

/-!
# Constant deletion counts force an unchanged median
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Median

open scoped Classical
open Wiring Ungar
variable {P Q A B V : Finset ℂ} {x y z p q a b c : ℂ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem fixed (ha : a∉A) (hb : b∉B) (hs : A ⊆ P) (ht : B ⊆ P)
    (hu : A.card = h) (hv : B.card = h)
    (hp : ∀ p∈P, shared A B a b p = (A∩B).card)
    (hi : 0 < (A∩B).card) : a=b := by
  by_contra he
  have aux (x : ℂ) (hx : x∈P) : ind (x∈A ∧ x∈B) =
      ind (x∈A ∧ a∈B) + ind (x∈B ∧ b∈A) := by
    have hf := promote_inter_both ha hb x
    rw [show (promote A a x ∩ promote B b x).card = (A∩B).card from hp x hx,
      show ind (x∈A ∧ x∈B ∧ a=b) = 0 by simp [ind,he]] at hf
    omega
  have h₁ : a∉B := by
    intro hag
    have hex : ¬A ⊆ B := by
      intro h
      exact ha ((eq_of_subset_of_card_le h (by omega)).symm ▸ hag)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hex
    have := aux x (hs hx)
    simp [ind,hx,hx',hag] at this
  have h₂ : b∉A := by
    intro hbg
    have hex : ¬B ⊆ A := by
      intro h
      exact hb ((eq_of_subset_of_card_le h (by omega)).symm ▸ hbg)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hex
    have := aux x (ht hx)
    simp [ind,hx,hx',hbg] at this
  obtain ⟨x,hx⟩ := card_pos.mp hi
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have := aux x (hs hx)
  simp [ind,hx,hx',h₁,h₂] at this

theorem Sharp.pinned (H : Sharp P h) (hi : i<2*h) (ha : a∈P) (hb : b∈P)
    (he : slot P i a=h) (he' : slot P (i+1) b=h) : a=b := by
  let A := bottom P h (slot P i)
  let B := bottom P h (slot P (i+1))
  have hn := H.size
  have hs : A ⊆ P := filter_subset ..
  have ht : B ⊆ P := filter_subset ..
  have hu : A.card=h := (H.proj.board i).bottom (by omega)
  have hv : B.card=h := (H.proj.board (i+1)).bottom (by omega)
  have hw : ¬P ⊆ A∪B := by
    intro hf
    have := (card_le_card hf).trans (card_union_le A B)
    omega
  obtain ⟨p,hp,hh⟩ := not_subset.mp hw
  have hq : shared A B a b p = (A∩B).card := by
    simp [shared,promote,show p∉A from fun hx => hh (mem_union_left _ hx),
      show p∉B from fun hx => hh (mem_union_right _ hx)]
  have hh₁ (x : ℂ) (hx : x∈P) : amount (P.erase x) h i + shared A B a b x = h :=
    H.complement hx ha hb he he'
  have h₁ := hh₁ p hp
  apply fixed (show a∉A by simp [A,bottom,he]) (show b∉B by simp [B,bottom,he']) hs ht hu hv
  · intro q hx
    have := hh₁ q hx
    rw [H.amount_eq hx hp hi] at this
    omega
  have := (H.full hp).strict i
  omega

theorem Sharp.still (H : Sharp P h) (ha : a∈P) (he : slot P 0 a = h) (hi : i≤2*h) :
    slot P i a = h := by
  induction i with
  | zero => exact he
  | succ i ih =>
    obtain ⟨b,hb,hb'⟩ := (H.proj.board (i+1)).get (show h<P.card by rw [H.size];omega)
    rw [H.pinned (i:=i) hi ha hb (ih (by omega)) hb',hb']

end Median

end Directions
