module

public import Directions.Classification.Escape28DensePack

/-!
# At each medium occupancy scale the loaded centers form one small cluster
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P S T : Finset ℂ} {x y : ℂ} {B q r t δ : ℝ} {a Q j : ℕ}

theorem uncovered (P S T : Finset ℂ) (q t δ : ℝ) (Q : ℕ) :
    remainder P T q t ⊆ ((P \ S) ×ˢ P) ∪ (P ×ˢ (P \ S)) ∪ edges P (rare P S q δ Q) q ∪
      edges P (richCodes P δ Q \ caps (codes P) T t) q := by
  rintro ⟨x,y⟩ he
  obtain ⟨hl,hn⟩ := mem_sdiff.mp he
  obtain ⟨⟨hx,hy,hne⟩,hxy⟩ := mem_long.mp hl
  by_cases hx' : x ∈ S
  · by_cases hy' : y ∈ S
    · have hh : (x,y) ∈ long S q := mem_long.mpr ⟨⟨hx',hy',hne⟩,hxy⟩
      rcases lt_or_ge (Q^5*(node (codes P) δ (code (x-y))).card) P.card with h|h
      · exact mem_union_left _ (mem_union_right _
          (mem_edges.mpr ⟨hl,mem_filter.mpr ⟨mem_image_of_mem edgeCode hh,h⟩⟩))
      · refine mem_union_right _ (mem_edges.mpr ⟨hl,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨code_sub_mem hx hy hne,h⟩,?_⟩⟩)
        intro hc
        obtain ⟨d,hd,he⟩ := mem_biUnion.mp hc
        exact hn (mem_biUnion.mpr ⟨d,hd,mem_edges.mpr ⟨hl,he⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨hy,hy'⟩⟩)))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_product.mpr ⟨mem_sdiff.mpr ⟨hx,hx'⟩,hy⟩)))

theorem far_cost (hs : Sparse P q (P.card/a)) (hx : x ∈ P) (he : x ≠ y) :
    a*(P \ farSide P q x y).card ≤ P.card := by
  have hh : P \ farSide P q x y ⊆
        P.filter fun p => |det (direction x y) p-det (direction x y) x| ≤ q := by
      intro p hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact mem_filter.mpr ⟨hp,le_of_not_gt fun h => hn (mem_filter.mpr ⟨hp,h⟩)⟩
  exact (Nat.mul_le_mul_left a ((card_le_card hh).trans
      (hs _ (direction_unit he) _ hx))).trans (Nat.mul_div_le ..)

theorem remainder_count (hg : General P)
    (hs : a*(P \ S).card ≤ P.card)
    (hr : a*(rare P S q δ Q).card ≤ P.card)
    (hm : a*(richCodes P δ Q \ caps (codes P) T t).card ≤ P.card) :
    a*(remainder P T q t).card ≤ 4*P.card^2 := by
  have hc := (card_le_card (uncovered P S T q t δ Q)).trans (card_union_le ..)
  have he := hc.trans (Nat.add_le_add_right (card_union_le ..) _)
  have hf := he.trans (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _)
  rw [card_product,card_product] at hf
  have hh := edges_bound hg (rare P S q δ Q) q
  have hk := edges_bound hg (richCodes P δ Q \ caps (codes P) T t) q
  linarith only [Nat.mul_le_mul_left a hf, Nat.mul_le_mul_left P.card hs,
    Nat.mul_le_mul_left P.card hr, Nat.mul_le_mul_left P.card hm,
    Nat.mul_le_mul_left a hh,Nat.mul_le_mul_left a hk]

theorem one_cluster (hs : Slack P B a q) (hB : 0 < B)
    (hu : Sparse P q (P.card/a)) (hq : 0 < q) (hsmall : 16*q ≤ 1)
    (hr : 0 < r) (hrq : r ≤ q) (hj : 0 < j)
    (hQ : Q = 2^j) (hlarge : 16*a ≤ Q) (hn : Q^6 ≤ P.card)
    (hx : x ∈ loaded P r Q) (hy : y ∈ loaded P r Q) :
    aperture q a j * ‖y-x‖ * q^3 < 32*r*B^3 := by
  by_cases he : x = y
  · rw [he,sub_self,norm_zero,mul_zero,zero_mul]
    positivity
  by_contra! hfar
  have ha : a ≤ Q := by omega
  have hp : 0 < Q := by have hh := hs.two; omega
  have hδ : 0 < aperture q a j := pow_pos hq _
  obtain ⟨F,hF,hf⟩ := locator hs hx hy he hq hr hrq hfar
  have hh := rare_count (show farSide P q x y ⊆ P from filter_subset _ _) hp hF hf hδ
  have hr' : a*(rare P (farSide P q x y) q (aperture q a j) Q).card ≤ P.card := by
    linarith only [hh,Nat.mul_le_mul_right (rare P (farSide P q x y) q (aperture q a j) Q).card hlarge]
  obtain ⟨t,T,h,ht,hsep,hl,hm⟩ := pack_rich hs hq hsmall hQ hj ha hn
  exact (spread h hs ht hsep hl).not_ge (remainder_count hs.general (far_cost hu (mem_filter.mp hx).1 he) hr' hm)

end Directions.BandGap.Escape28
