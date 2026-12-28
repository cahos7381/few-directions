module

public import Directions.NearMinimum.SpareFull

/-!
# One or two poles for sets with more than one interior point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hidden

variable {P A Q : Finset ℂ} {p x : ℂ} {h C : ℕ}

structure Pair (P A : Finset ℂ) (p : ℂ) (h : ℕ) : Prop where
  large : 40 < h
  even : Even h
  poly : OneLayer A h
  gen : General P
  eq : P = insert (-p) (insert p A)
  nz : p ≠ 0
  off : ‖p‖ ≠ 1

namespace Pair

theorem pos (a : Pair P A p h) : 0 < h := by have := a.large;omega

theorem unit (a : Pair P A p h) (hx : x ∈ A) : ‖x‖ = 1 :=
  roots_unit a.pos (a.poly.sub hx)

theorem sub (a : Pair P A p h) : A ⊆ P := by
  rw [a.eq]
  exact (subset_insert ..).trans (subset_insert ..)

theorem plus (a : Pair P A p h) : p ∈ P := by rw [a.eq];simp

theorem minus (a : Pair P A p h) : -p ∈ P := by rw [a.eq];simp

theorem full (a : Pair P A p h) : P ⊆ Twin.config h p := by
  rw [a.eq]
  exact insert_subset_insert _ (insert_subset_insert _ a.poly.sub)

theorem hp (a : Pair P A p h) : p ∉ A := fun h => a.off (a.unit h)

theorem hn (a : Pair P A p h) : -p ∉ insert p A := by
  intro h
  rcases mem_insert.mp h with e|h
  · exact a.nz (neg_eq_self.mp e)
  exact a.off (by rw [←norm_neg];exact a.unit h)

theorem card (a : Pair P A p h) : P.card = A.card+2 := by
  rw [a.eq,card_insert_of_notMem a.hn,card_insert_of_notMem a.hp]

theorem nonsymmetric (a : Pair P A p h) (ho : Odd P.card ∨ Odd (innerPoints P).card) :
    ∃ x ∈ A, -x ∉ A := by
  have hz := Filling.no_centre a.gen a.plus a.minus a.nz
  rcases ho with ho|ho
  · apply odd_asymmetric _ (fun h => hz (a.sub h))
    rw [Nat.odd_iff,a.card] at ho
    rw [Nat.odd_iff]
    omega
  by_contra! h
  apply inner_not_symmetric ho hz
  intro x hx
  rw [a.eq] at hx
  simp only [mem_insert] at hx
  rcases hx with rfl|rfl|hx
  · rw [neg_neg];exact a.plus
  · exact a.minus
  exact a.sub (h _ hx)

theorem three (a : Pair P A p h) (ho : Odd P.card ∨ Odd (innerPoints P).card)
    (hm : (codes P).card+3 = 2*P.card) : 2*(innerPoints P).card+3 ≤ P.card := by
  obtain ⟨z,hz,hneg,hb,hg,hs⟩ := Filling.asym_restore a.gen a.plus a.minus a.nz a.off
    a.sub a.pos a.even a.poly (a.nonsymmetric ho)
  have hsize := card_insert_of_notMem hz
  have hc := a.card
  have b : Restored P (insert z A) p h := by
    refine ⟨a.pos,a.even,hb,a.plus,a.minus,a.nz,a.off,?_,a.gen,hg,hs,by omega⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Or.inr (a.sub hneg)
    exact Or.inl (a.sub hx)
  obtain ⟨r,hr,_,hle,hi⟩ := b.three (by have := a.large;omega) a.full (by omega) hm
  rw [Nat.odd_iff,Nat.odd_iff] at ho
  have := a.large
  omega

end Pair

theorem polar (ho : Outlying Q p h) (hg : General Q) (hn : 10^6 ≤ Q.card)
    (hm : (lines Q).card ≤ 2*Q.card) :
    (40 < h ∧ Q = insert p (onCircle Q)) ∨ Pair Q (onCircle Q) p h := by
  rw [card_lines] at hm
  let A := onCircle Q
  have hs : A ⊆ Q := filter_subset ..
  have hsize : Q.card ≤ A.card+3 := ho.size_zero
  have hlarge : 55 ≤ A.card := by omega
  have hN : 40 < h := by have : A.card ≤ h := ho.regular.size ho.pos;omega
  have hz : 0 ∉ Q := by
    intro h
    have m := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hall : Q ⊆ insert (-p) (insert p A) := by
    intro x hx
    by_cases he : x ∈ A
    · exact mem_insert_of_mem (mem_insert_of_mem he)
    have hy := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at hy ⊢
    rcases hy with e|e|e
    · exact (hz (e ▸ hx)).elim
    · exact Or.inr (Or.inl e)
    exact Or.inl e
  by_cases hop : -p ∈ Q
  · have he : Even h := by
      by_contra h
      have := Filling.odd_many hg ho.mem hop ho.nz ho.off hs
        (Nat.not_even_iff_odd.mp h) ho.regular ho.size hlarge
      omega
    exact Or.inr ⟨hN,he,ho.regular,hg,Subset.antisymm hall
      (insert_subset hop (insert_subset ho.mem hs)),ho.nz,ho.off⟩
  exact Or.inl ⟨hN,Subset.antisymm (fun _ hx =>
    (mem_insert.mp (hall hx)).resolve_left (fun e => hop (e ▸ hx))) (insert_subset ho.mem hs)⟩


theorem hull_six {n k : ℕ} (hc : 0 < C) (hn : sevenThreshold C ≤ n) (ha : n ≤ C*(n-k)) :
    k+6 ≤ n := hull_large hc hn ha

theorem reduction (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card ≤ 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (ha : P.card ≤ C*(P.card - (innerPoints P).card)) :
    P.card+2*(innerPoints P).card ≤ (lines P).card ∨
    ∃ (F : PlaneMap) (A : Finset ℂ) (p : ℂ) (h : ℕ), Pair (P.image F) A p h := by
  have hl := (sevenThreshold_large hc).trans hn
  obtain ⟨V,hs,hv,hsize⟩ := hg.convex_part (by omega)
  have hb : P.card ≤ C*V.card := by rwa [show V.card = P.card - (innerPoints P).card by omega]
  obtain ⟨F,hF⟩ := alternatives hc hn hg hm hs hv hb
  have h₁ := card_image_of_injective P F.injective
  have h₂ := card_inner_image F P
  have h₃ := card_lines_affine F P
  have hG := hg.image_affine F
  have h₄ := hull_six hc hn ha
  obtain ⟨p,h,ho⟩ := OpenConics.outlying hG hF (by omega) (by omega)
  rcases polar ho hG (by omega) (by omega) with ⟨hh,he⟩|a
  · have hm := lower (by omega : 8 < h) ho.regular (p := p) (by rw [←he];exact hG)
      (by rw [←he];omega)
    rw [←he,←card_lines] at hm
    exact Or.inl (by omega)
  exact Or.inr ⟨F,_,_,_,a⟩

theorem three_necessary (hc : 0 < C) (hn : sevenThreshold C ≤ P.card)
    (hg : General P) (hm : (lines P).card+3 = 2*P.card) (hi : 2 ≤ (innerPoints P).card)
    (ha : P.card ≤ C*(P.card - (innerPoints P).card)) :
    2*(innerPoints P).card + 3 ≤ P.card ∨ Even P.card ∧ Even (innerPoints P).card := by
  rcases reduction hc hn hg (by omega) hi ha with h|⟨F,A,p,h,a⟩
  · exact Or.inl (by omega)
  by_cases h' : Even P.card ∧ Even (innerPoints P).card
  · exact Or.inr h'
  have ho : Odd (P.image F).card ∨ Odd (innerPoints (P.image F)).card := by
    rw [card_image_of_injective _ F.injective,card_inner_image,←Nat.not_even_iff_odd,
      ←Nat.not_even_iff_odd]
    tauto
  have hv := a.three ho (by rw [←card_lines,card_lines_affine,card_image_of_injective _ F.injective];exact hm)
  rw [card_inner_image,card_image_of_injective _ F.injective] at hv
  exact Or.inl hv

end Hidden

end Directions
