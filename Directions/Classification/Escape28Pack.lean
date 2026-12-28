module

public import Directions.Classification.Escape28Threshold

/-!
# Disjoint enlarged direction windows retaining almost every original label
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P D T W : Finset ℂ} {a L : ℕ} {r s q t u v : ℝ}

def caps (D T : Finset ℂ) (t : ℝ) := T.biUnion (node D t)

theorem caps_sub (D T : Finset ℂ) (t : ℝ) : caps D T t ⊆ D := by
  intro d hd
  obtain ⟨_,_,hh⟩ := mem_biUnion.mp hd
  exact (mem_node.mp hh).1

theorem nodes_disjoint (D : Finset ℂ) (hs : BandGap.Apart T u) (htu : t ≤ u) :
    (T : Set ℂ).PairwiseDisjoint (node D t) :=
  fun _ hx _ hy he => (parts_disjoint D T u hx hy he).mono
    ((node_mono _ _ htu).trans (node_part hs hx)) ((node_mono _ _ htu).trans (node_part hs hy))

theorem cap_sum (D : Finset ℂ) (hs : BandGap.Apart T u) (htu : t ≤ u) :
    (∑ d ∈ T, (node D t d).card) ≤ D.card := by
  rw [← card_biUnion (nodes_disjoint D hs htu)]
  exact card_le_card (caps_sub D T t)

theorem tighten (hw : W ⊆ D) (ht : 0 < t) (htu : t ≤ u) (huv : 2*u ≤ v) (ha : 0 < a)
    (hg : ∀ d ∈ W, ((node D v d).card:ℝ) ≤ (1+(a:ℝ)⁻¹) * (node D t d).card) :
    ∃ T ⊆ W, BandGap.Apart T u ∧ a*(W \ caps D T t).card ≤ D.card := by
  obtain ⟨T,hT,hs,hc⟩ := net W (ht.le.trans htu)
  have hsub : caps D T t ⊆ used D T u := by
    intro x hx
    obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨d,hd,node_part hs hd (node_mono _ _ htu hx)⟩
  have hcount : a*(used D T u).card ≤ a*(caps D T t).card + (caps D T t).card := by
    rw [used_card,caps,card_biUnion (nodes_disjoint _ hs htu),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hcard := card_le_card (part_node D T huv d)
    have h' : ((part D T u d).card:ℝ) ≤ (1+(a:ℝ)⁻¹)*(node D t d).card :=
      (Nat.cast_le.mpr hcard).trans (hg _ (hT hd))
    have h₀ : 0 < (a:ℝ) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left h' h₀.le
    rw [← mul_assoc,mul_add,mul_inv_cancel₀ h₀.ne',mul_one,add_mul,one_mul] at h₁
    exact_mod_cast h₁
  have hc' : W \ caps D T t ⊆ used D T u \ caps D T t :=
    sdiff_subset_sdiff (parts_cover hw hc) Subset.rfl
  refine ⟨T,hT,hs,(Nat.mul_le_mul_left a (card_le_card hc')).trans ?_⟩
  rw [card_sdiff_of_subset hsub,Nat.mul_sub]
  have := card_le_card (caps_sub D T t)
  omega

theorem Slice.pack (h : Slice P D a L s r q t) (hu : s ≤ 1/2) (ha : 0 < a)
    (hm : D.card ≤ 2*P.card) :
    ∃ T ⊆ D, BandGap.Apart T (t/q^2) ∧
      a*((D \ caps D T t).card + (unstable P L q t).card) ≤ 3*P.card := by
  have hp := h.pos
  have ht := h.start
  have hq : 2*q^2 ≤ 1 := by nlinarith [h.small]
  have h₁ : t ≤ t/q^2 := (le_div_iff₀ (by positivity)).mpr
    (mul_le_of_le_one_right ht.le (by linarith))
  have h₂ : 2*(t/q^2) ≤ t/q^4 := by
    field_simp
    linarith
  let W := D \ bad D a q t
  have hw : W ⊆ D := sdiff_subset
  obtain ⟨T,hT,hs,hc⟩ := tighten hw ht h₁ h₂ ha (by
    intro d hd
    obtain ⟨hD,hb⟩ := mem_sdiff.mp hd
    exact le_of_not_gt fun hh => hb (mem_filter.mpr ⟨hD,hh⟩))
  have hs' : D \ caps D T t ⊆ bad D a q t ∪ (W \ caps D T t) := by
    intro d hd
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
    exact mem_union.mpr ((em _).imp_right fun h => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hd,h⟩,hn⟩)
  have hh := Nat.mul_le_mul_left a ((card_le_card hs').trans (card_union_le ..))
  refine ⟨T,hT.trans hw,hs,?_⟩
  linarith only [h.cost,hm,hc,hh]

end Directions.BandGap.Escape28
