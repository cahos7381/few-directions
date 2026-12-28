module

public import Directions.Reduction.BandGapCover

/-!
# Choose a common scale with few uncovered witness directions
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions

namespace BandGap

variable {α : Type*} [PseudoMetricSpace α] {T W D : Finset α} {x y : α} {r s : ℝ}

def used (D T : Finset α) (r : ℝ) := T.biUnion (part D T r)

theorem used_sub (D T : Finset α) (r : ℝ) : used D T r ⊆ D := by
  intro y hy
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
  exact (mem_part.mp hx).1

theorem used_card (D T : Finset α) (r : ℝ) :
    (used D T r).card = ∑ x ∈ T, (part D T r x).card :=
  card_biUnion (parts_disjoint D T r)

theorem used_inter_card (D T W : Finset α) (r : ℝ) :
    (W ∩ used D T r).card = ∑ x ∈ T, (W ∩ part D T r x).card := by
  have h : W ∩ used D T r = T.biUnion (fun x => W ∩ part D T r x) := by
    ext y
    simp [used, and_left_comm, exists_and_left]
  rw [h]
  apply card_biUnion
  intro x hx y hy hne
  exact (parts_disjoint D T r hx hy hne).mono
    inter_subset_right inter_subset_right

theorem node_mono (D : Finset α) (x : α) (hrs : r ≤ s) :
    node D r x ⊆ node D s x := by
  intro y hy
  obtain ⟨hd,hr⟩ := mem_node.mp hy
  exact mem_node.mpr ⟨hd,hr.trans hrs⟩

variable {H L : ℕ} {k ρ : ℝ} {radius : ℕ → ℝ}

def sizeAt (D : Finset α) (radius : ℕ → ℝ) (x : α) (j : ℕ) : ℝ :=
  (node D (radius j) x).card

theorem size_anti (D : Finset α) (h : Antitone radius) (x : α) :
    Antitone (sizeAt D radius x) := by
  intro a b hab
  exact Nat.cast_le.mpr (card_le_card (node_mono D x (h hab)))

/-- Select a scale and disjoint label groups around a large part of the witnesses.
The enlarged balls at the preceding scale may overlap. -/
theorem select (hw : W ⊆ D) (hH : 0 < H) (hρ : 1 < ρ) (hk : 0 < k)
    (hr : ∀ j, 0 ≤ radius j) (ha : Antitone radius)
    (hsize : (D.card : ℝ) ≤ ρ ^ L * k)
    (hdense : ∀ x ∈ W, k ≤ (node D (radius H) x).card) :
    ∃ j < H, ∃ T ⊆ W, Apart T (radius (j+1)) ∧
      (W \ used D T (radius (j+1))).card * H ≤ W.card * L ∧
      ∀ x ∈ T, x ∈ part D T (radius (j+1)) x ∧
        k ≤ (part D T (radius (j+1)) x).card ∧
        ((node D (radius j) x).card : ℝ) ≤ ρ * (part D T (radius (j+1)) x).card := by
  let u := sizeAt D radius
  have hs : ∀ x ∈ W, u x 0 ≤ ρ ^ L * k := by
    intro x _
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hsize
  obtain ⟨j,hj,hbad⟩ := poor_pick W u hH hρ hk (fun x _ => size_anti D ha x) hs hdense
  let A := W \ poor W u ρ j
  have hw' : A ⊆ W := sdiff_subset
  obtain ⟨T,ht,hsep,hcov⟩ := net A (hr (j+1))
  have ht' := Subset.trans ht hw'
  refine ⟨j,hj,T,ht',hsep,?_,?_⟩
  · have hcov' := parts_cover (Subset.trans hw' hw) hcov
    have hmiss : W \ used D T (radius (j+1)) ⊆ poor W u ρ j := by
      intro y hy
      obtain ⟨hyw,hyn⟩ := mem_sdiff.mp hy
      by_contra hn
      exact hyn (hcov' (mem_sdiff.mpr ⟨hyw,hn⟩))
    exact le_trans (Nat.mul_le_mul_right H (card_le_card hmiss)) hbad
  · intro x hx
    have hxw := ht' hx
    have hsub : node D (radius (j+1)) x ⊆ part D T (radius (j+1)) x :=
      node_part hsep hx
    have hs' : u x (j+1) ≤ (part D T (radius (j+1)) x).card :=
      Nat.cast_le.mpr (card_le_card hsub)
    have hn : ¬ ρ * u x (j+1) < u x j := by
      intro h
      exact (mem_sdiff.mp (ht hx)).2 (mem_filter.mpr ⟨hxw,h⟩)
    refine ⟨hsub (mem_node.mpr ⟨hw hxw,?_⟩),?_,?_⟩
    · simpa using hr (j+1)
    · exact le_trans (hdense x hxw)
        (le_trans (size_anti D ha x (Nat.succ_le_of_lt hj)) hs')
    · exact le_trans (le_of_not_gt hn)
        (mul_le_mul_of_nonneg_left hs' (le_trans zero_le_one hρ.le))

end BandGap

end Directions
