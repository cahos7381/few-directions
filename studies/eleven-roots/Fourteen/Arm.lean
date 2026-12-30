/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Finite

/-!
# Three available vertices in a four-point orbit
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

open _root_.Fourteen.Torsion Chord

variable {i j : Fin 5} {r : Fin 4} {w : ℂ} {S : Finset ℕ} {U : Finset ℂ}
  {F : Form}

def arm (i : Fin 5) (r : Fin 4) : Finset ℕ :=
  {pin i r, rev (pin i r), mate i r}

def pre (w : ℂ) (i : Fin 5) (U : Finset ℂ) :=
  (labels i).filter (fun k => w^k ∈ U)

theorem pre_subset (w : ℂ) (i : Fin 5) (U : Finset ℂ) : pre w i U ⊆ labels i :=
  filter_subset ..

theorem pre_big (hu : U ⊆ model w i) : U.card ≤ (pre w i U).card := by
  have h : U ⊆ (pre w i U).image (fun n => w^n) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hu ht)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,ht⟩,rfl⟩
  exact (card_le_card h).trans card_image_le

theorem arm_data (i : Fin 5) (r : Fin 4) (hr : r ≠ 0) :
    block i r ⊆ labels i ∧ arm i r ⊆ block i r ∧
    rev (mate i r) ∈ block i r ∧ rev (mate i r) ∉ arm i r ∧
    pin i r ≠ rev (pin i r) ∧ pin i r ≠ mate i r ∧ rev (pin i r) ≠ mate i r := by
  fin_cases i <;> fin_cases r <;> first | exact (hr rfl).elim | decide +kernel

theorem arm_card (i : Fin 5) (r : Fin 4) (hr : r ≠ 0) : (arm i r).card = 3 := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := arm_data i r hr
  exact card_eq_three.mpr ⟨_,_,_,h₁,h₂,h₃,rfl⟩

set_option maxHeartbeats 2000000 in
theorem block_disjoint (i : Fin 5) :
    Disjoint (block i 1) (block i 2) ∧ Disjoint (block i 1) (block i 3) ∧
    Disjoint (block i 2) (block i 3) := by
  fin_cases i <;> decide +kernel

theorem large_block (hs : S ⊆ labels i) (h : 10 ≤ S.card) :
    ∃ r : Fin 4, r ≠ 0 ∧ ∃ n ∈ block i r, ∀ k ∈ block i r, k ≠ n → k ∈ S := by
  let D (r : Fin 4) := block i r \ S
  have ht (r : Fin 4) (hr : r ≠ 0) : D r ⊆ labels i \ S :=
    sdiff_subset_sdiff (arm_data i r hr).1 (Subset.refl _)
  have hh : ∃ r : Fin 4, r ≠ 0 ∧ (D r).card ≤ 1 := by
    by_contra! hh
    have h₁ := hh 1 (by decide)
    have h₂ := hh 2 (by decide)
    have h₃ := hh 3 (by decide)
    obtain ⟨h₁₂,h₁₃,h₂₃⟩ := block_disjoint i
    have hc := card_le_card (union_subset (union_subset (ht 1 (by decide)) (ht 2 (by decide)))
      (ht 3 (by decide)))
    have hd (r) : D r ⊆ block i r := sdiff_subset
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨h₁₃.mono (hd 1) (hd 3),h₂₃.mono (hd 2) (hd 3)⟩),
      card_union_of_disjoint (h₁₂.mono (hd 1) (hd 2)),card_sdiff_of_subset hs,labels_length] at hc
    omega
  obtain ⟨r,hr,hc⟩ := hh
  refine ⟨r,hr,?_⟩
  by_cases he : ∃ n ∈ block i r, n ∉ S
  · obtain ⟨n,hn,hn'⟩ := he
    exact ⟨n,hn,fun k hk he => by_contra fun e =>
      he (card_le_one.mp hc k (mem_sdiff.mpr ⟨hk,e⟩) n (mem_sdiff.mpr ⟨hn,hn'⟩))⟩
  push Not at he
  exact ⟨_,(arm_data i r hr).2.2.1,fun k hk _ => he k hk⟩

end Fourteen.Packing
