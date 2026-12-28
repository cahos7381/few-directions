module

public import Directions.Classification.Escape28Reps

/-!
# One parity of all active strips is a chain family
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T A : Finset ℂ} {q t B : ℝ} {L U : ℕ} {d u : ℂ} {i j k : ℤ}
variable {Z : ℂ → ℂ} {F : ℂ × ℤ → Finset ℂ}

def layers (P : Finset ℂ) (u : ℂ) (B q t : ℝ) (k : ℤ) :=
  (P.biUnion (slots u B t)).filter fun i => i%2=k ∧ activeSlab P u B q t i

def cells (P T : Finset ℂ) (Z : ℂ → ℂ) (B q t : ℝ) (k : ℤ) :=
  T.biUnion fun d => (layers P (Z d) B q t k).image fun i => (d,i)

def cell (P : Finset ℂ) (Z : ℂ → ℂ) (B t : ℝ) (v : ℂ × ℤ) :=
  slab P (Z v.1) B t v.2

def quota (P : Finset ℂ) (q t : ℝ) (d : ℂ) := (node (codes P) (t/q^2) d).card

theorem layer_iff :
    i ∈ layers P u B q t k ↔ i%2=k ∧ activeSlab P u B q t i := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx,_⟩ := h.2
  obtain ⟨hx,hi⟩ := slab_mem.mp hx
  exact mem_biUnion.mpr ⟨x,hx,hi⟩

theorem cells_iff : (d,i) ∈ cells P T Z B q t k ↔ d ∈ T ∧ i ∈ layers P (Z d) B q t k := by
  simp [cells]

theorem layer_total (h : Strips P B q t) (u : ℂ) (k : ℤ) :
    (∑ i ∈ layers P u B q t k, (slab P u B t i).card) ≤ P.card := by
  have hd : (layers P u B q t k : Set ℤ).PairwiseDisjoint (slab P u B t) := by
    intro i hi j hj hne
    have he := (layer_iff.mp hi).1.trans (layer_iff.mp hj).1.symm
    exact slab_disjoint h u he hne
  rw [← card_biUnion hd]
  apply card_le_card
  intro p hp
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp hp
  exact (slab_mem.mp hx).1

theorem cell_sum (h : Strips P B q t) (hs : BandGap.Apart T (t/q^2))
    (hm : (codes P).card ≤ 2*P.card) (Z : ℂ → ℂ) (k : ℤ) :
    (∑ v ∈ cells P T Z B q t k, (cell P Z B t v).card * quota P q t v.1) ≤ 2*P.card^2 := by
  let I := fun d => (layers P (Z d) B q t k).image fun i => (d,i)
  have hd : (T : Set ℂ).PairwiseDisjoint I := by
    intro x hx y hy hne
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,he⟩ := mem_image.mp hw
    exact hne (Prod.mk.inj he).1.symm
  unfold cells
  rw [sum_biUnion hd]
  apply le_trans (b := ∑ d ∈ T, P.card * quota P q t d)
  · apply sum_le_sum
    intro d _
    rw [sum_image (fun i _ j _ h => (Prod.mk.inj h).2)]
    change (∑ i ∈ layers P (Z d) B q t k, (slab P (Z d) B t i).card * quota P q t d) ≤ _
    rw [← sum_mul]
    exact Nat.mul_le_mul_right _ (layer_total h _ _)
  · rw [← mul_sum]
    exact (Nat.mul_le_mul_left P.card ((cap_sum (codes P) hs le_rfl).trans hm)).trans_eq (by ring)

theorem cell_family (h : Strips P B q t) (hs : BandGap.Apart T (t/q^2))
    (hz : Supports T Z) (hn : ∀ d ∈ T, t/q^2 < dist d (code I))
    (hf : ∀ v, Representatives A (cell P Z B t v) (F v) q L) (k : ℤ) :
    Family P (cells P T Z B q t k) F := by
  refine ⟨h.regular,fun v _ => (hf v).sub.trans (slab_sub ..),?_⟩
  rintro ⟨x,i⟩ hi ⟨y,j⟩ hj hne
  obtain ⟨hx,hi⟩ := cells_iff.mp hi
  obtain ⟨hy,hj⟩ := cells_iff.mp hj
  by_cases he : x = y
  · subst y
    have hpar := (layer_iff.mp hi).1.trans (layer_iff.mp hj).1.symm
    exact slab_apart h hpar (fun eq => hne (Prod.ext rfl eq))
      (hf (x,i)).sub (hf (x,j)).sub
  · obtain ⟨hx₁,hx₂⟩ := hz x hx
    obtain ⟨hy₁,hy₂⟩ := hz y hy
    have hp := h.size.pos
    have ht := h.size.start
    apply apart_of_cones hx₁ hy₁ (by positivity : 0 ≤ t/q^2) _ _ _
      (slab_cone h hx₁ (hf (x,i))) (slab_cone h hy₁ (hf (y,j)))
    · rw [hx₂]; exact hn _ hx
    · rw [hy₂]; exact hn _ hy
    · rw [hx₂,hy₂]; exact hs hx hy he

end Directions.BandGap.Escape28
