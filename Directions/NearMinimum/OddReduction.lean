module

public import Directions.NearMinimum.RestoreFull

/-!
# Boundary reduction without a small interior assumption

Odd total size or odd interior count rules out central symmetry. An
asymmetric pair of poles forces a punctured full polygon even at the
exceptional right angle.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

variable {P Q : Finset ℂ} {p : ℂ} {h C : ℕ}

def OddBoundary (Q : Finset ℂ) (p : ℂ) (h : ℕ) :=
  (∃ A, Q = insert p A ∧ Saturated A p h) ∨
  (Twin.Valid h p ∧ ∃ t ∈ roots h, Q = (Twin.config h p).erase t)

theorem Outlying.odd_boundary (ho : Outlying Q p h) (hg : General Q)
    (hn : 10^6 ≤ Q.card) (hod : Odd Q.card ∨ Odd (innerPoints Q).card)
    (hm : (lines Q).card+4 ≤ 2*Q.card) : 40 < h ∧ OddBoundary Q p h := by
  rw [card_lines] at hm
  let A := onCircle Q
  have hs : A ⊆ Q := filter_subset ..
  have hsize : Q.card ≤ A.card+3 := ho.size_zero
  have hlarge : 55 ≤ A.card := by omega
  have hN : 40 < h := by have : A.card ≤ h := ho.regular.size ho.pos; omega
  have hz : 0 ∉ Q := by
    intro h
    have m := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hb : Q.card ≤ A.card+2 := ho.size_nonzero hz
  have hall : ∀ x ∈ Q, x ∈ A ∨ x = p ∨ x = -p := by
    intro x hx
    by_cases he : x ∈ A
    · exact Or.inl he
    have h := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at h
    exact Or.inr (h.resolve_left (fun e => hz (e ▸ hx)))
  have hpos : p ∉ A := fun h => ho.off (onCircle_unit Q p h)
  have hpl := card_le_card (insert_subset ho.mem hs)
  rw [card_insert_of_notMem hpos] at hpl
  refine ⟨hN,?_⟩
  by_cases hopp : -p ∈ Q
  · have he : Even h := by
      by_contra h
      have := Filling.odd_many hg ho.mem hopp ho.nz ho.off hs
        (Nat.not_even_iff_odd.mp h) ho.regular ho.size hlarge
      omega
    have hn' : -p ∉ insert p A := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun e => ho.nz (neg_eq_self.mp e),fun h =>
        ho.off (by rw [← norm_neg]; exact onCircle_unit Q _ h)⟩
    have hlow := card_le_card (insert_subset hopp (insert_subset ho.mem hs))
    rw [card_insert_of_notMem hn',card_insert_of_notMem hpos] at hlow
    have hne : ∃ x ∈ A, -x ∉ A := by
      rcases hod with hod|hod
      · apply odd_asymmetric
        · rw [Nat.odd_iff] at hod ⊢;omega
        exact fun h => hz (hs h)
      by_contra! h
      apply inner_not_symmetric hod hz
      intro x hx
      rcases hall _ hx with ha|rfl|rfl
      · exact hs (h x ha)
      · exact hopp
      rw [neg_neg];exact ho.mem
    obtain ⟨x,hx,hneg,hr',hG,hc⟩ := Filling.asym_restore hg ho.mem hopp ho.nz ho.off
      hs ho.pos he ho.regular hne
    have hcount := card_insert_of_notMem hx
    have hsat := Chord.saturated hG (subset_insert ..) (mem_insert_self ..)
      ho.off ho.pos hr' (by have := card_le_card hc; omega)
    have hfull := hsat.restored_full he hs hneg hg ho.mem hopp
    have hc := hsat.contacts
    rw [hfull] at hG hc
    have v : Solo.Valid h p := ⟨by omega,ho.off,hG,hc⟩
    have hx' : x ∈ roots h := hfull ▸ mem_insert_self x A
    have hxp : p ≠ x := fun e => v.not_mem (e.symm ▸ hx')
    have hxn : -p ≠ x := fun e => ho.off (by rw [← norm_neg,e,roots_unit ho.pos hx'])
    refine Or.inr ⟨v.both he,x,hx',?_⟩
    rw [Twin.config,erase_insert_of_ne hxn,erase_insert_of_ne hxp,←hfull,erase_insert hx]
    apply Subset.antisymm _ (insert_subset hopp (insert_subset ho.mem hs))
    intro y hy
    simp only [mem_insert]
    rcases hall y hy with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have heq : Q = insert p A := by
    apply Subset.antisymm _ (insert_subset ho.mem hs)
    intro y hy
    rcases hall y hy with h|e|e
    · exact mem_insert_of_mem h
    · exact mem_insert.mpr (Or.inl e)
    · exact (hopp (e ▸ hy)).elim
  have hhi := congrArg Finset.card heq
  rw [card_insert_of_notMem hpos] at hhi
  have hsat := Chord.saturated hg hs ho.mem ho.off ho.pos ho.regular (by omega)
  exact Or.inl ⟨A,heq,hsat⟩

theorem odd_reduction (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hod : Odd P.card ∨ Odd (innerPoints P).card)
    (hm : (lines P).card+4 ≤ 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (ha : P.card ≤ C*(P.card - (innerPoints P).card)) :
    ∃ (F : PlaneMap) (h : ℕ) (p : ℂ), 40 < h ∧ OddBoundary (P.image F) p h := by
  have hL := (sevenThreshold_large hc).trans hn
  obtain ⟨V,hs,hv,hsize⟩ := hg.convex_part (by omega)
  have hb : P.card ≤ C*V.card := by rwa [show V.card = P.card - (innerPoints P).card by omega]
  obtain ⟨F,hF⟩ := alternatives hc hn hg (by omega) hs hv hb
  have h₁ := card_image_of_injective P F.injective
  have h₂ := card_inner_image F P
  have h₃ := card_lines_affine F P
  have hG := hg.image_affine F
  have hn' : 10^6 ≤ (P.image F).card := by omega
  have ho : Odd (P.image F).card ∨ Odd (innerPoints (P.image F)).card := by rwa [h₁,h₂]
  have hf : ∃ p h, Outlying (P.image F) p h := by
    rcases ho with h|h
    · exact hF.odd_off hG hn' h (by omega) (by omega)
    exact hF.odd_inner_off hG hn' h (by omega) (by omega)
  obtain ⟨p,h,hp⟩ := hf
  exact ⟨F,h,p,hp.odd_boundary hG hn' ho (by omega)⟩

end Directions
