module

public import Directions.NearMinimum.DilationCenter

/-!
# Bounded additive energy from the absence of conic six-sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

def NoSix (P : Finset ℂ) := ∀ X ⊆ P, OnConic X → X.card ≤ 5

def pairs (P : Finset ℂ) (w : ℂ) := P.filter fun x => w-x ∈ P

theorem fixed (hp : General P) (ht : 1<(pairs P w).card) (hx : x ∈ pairs P w) :
    x ≠ w-x := by
  intro he
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp ht
  have hy : ∃ y ∈ pairs P w, x ≠ y := by
    by_cases h : x=u
    · exact ⟨v,hv,h.symm ▸ hne⟩
    exact ⟨u,hu,h⟩
  obtain ⟨y,hy,hn⟩ := hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hh : w = x+x := by rw [←sub_eq_iff_eq_add];exact he.symm
  have h₁ : x ≠ w-y := by intro h;apply hn;linear_combination (norm:=abel) he-h
  have h₂ : y ≠ w-y := by
    intro h
    have hy : (2:ℝ) • y = (2:ℝ) • x := by
      rw [two_smul,two_smul,←hh]
      exact (sub_eq_iff_eq_add.mp h.symm).symm
    exact hn ((smul_right_injective ℂ (by norm_num : (2:ℝ) ≠ 0)) hy.symm)
  apply hp.turn_ne (mem_filter.mp hx).1 hy hy' hn h₁ h₂
  rw [hh]
  simp only [turn,det,add_re,add_im,sub_re,sub_im]
  ring

theorem pair_outside (hh : (∀ x ∈ X, w-x ∈ X)) (hx : p ∉ X) : w-p ∉ X :=
  fun hp => hx (by simpa using hh _ hp)

theorem at_most_four (hp : General P) (hs : NoSix P) (w : ℂ) : (pairs P w).card ≤ 4 := by
  by_contra! ht
  have hd (x) (hx : x ∈ pairs P w) := fixed hp (by omega : 1<(pairs P w).card) hx
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(pairs P w).card by omega)
  have h₁ : ({x,w-x} : Finset ℂ).card = 2 := card_eq_two.mpr ⟨_,_,hd x hx,rfl⟩
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,w-x} : Finset ℂ).card < (pairs P w).card by omega)
  have hn' := pair_outside (w:=w) (by simp) hn
  have h₂ : ({y,w-y,x,w-x} : Finset ℂ).card = 4 := by
    rw [card_insert_of_notMem (by rw [mem_insert,not_or];exact ⟨hd y hy,hn⟩),
      card_insert_of_notMem hn',h₁]
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,w-y,x,w-x} : Finset ℂ).card < (pairs P w).card by omega)
  have hz'' := pair_outside (w:=w) (by simp) hz'
  have h₃ : ({z,w-z,y,w-y,x,w-x} : Finset ℂ).card = 6 := by
    rw [card_insert_of_notMem (by rw [mem_insert,not_or];exact ⟨hd z hz,hz'⟩),
      card_insert_of_notMem hz'',h₂]
  have hn₁ : y ≠ x ∧ y ≠ w-x := by simpa using hn
  have he := central_six (hp.turn_ne (mem_filter.mp hx).1 (mem_filter.mp hx).2
    (mem_filter.mp hy).1 (hd x hx) hn₁.1.symm hn₁.2.symm) z
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  have hz₁ := mem_filter.mp hz
  have he' : ({x,w-x,y,w-y,z,w-z} : Finset ℂ) = {z,w-z,y,w-y,x,w-x} := by
    ext t; simp only [mem_insert,mem_singleton];tauto
  rw [he'] at he
  have hh := hs _ (by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto) he
  omega

end Dilations

end Directions
