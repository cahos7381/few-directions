module

public import Directions.Occupancy.GridCuts

/-!
# Joining two partitions by their lowest common heights
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid

variable {α : Type*} {T : Finset α} {x y z : α → ℝ} {b c : α → ℕ} {U V : Finset ℝ}
  {L K r s : ℕ}

theorem minima (T : Finset α) (b : α → ℕ) (z : α → ℝ) :
    ∃ w : ℕ → ℝ, ∀ i ∈ T, w (b i) ≤ z i ∧ ∃ j ∈ T, b j = b i ∧ z j = w (b i) := by
  have h (l) (_hl : l ∈ T.image b) :
      ∃ u, (∀ i ∈ T, b i = l → u ≤ z i) ∧ ∃ j ∈ T, b j = l ∧ z j = u := by
    have hne : (T.filter fun i => b i = l).Nonempty := by
      obtain ⟨i,hi,he⟩ := mem_image.mp _hl
      exact ⟨_,mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨j,hj,hmin⟩ := exists_min_image _ z hne
    exact ⟨_,fun _ hi he => hmin _ (mem_filter.mpr ⟨hi,he⟩),j,(mem_filter.mp hj).1,
      (mem_filter.mp hj).2,rfl⟩
  choose! w hw using h
  exact ⟨w,fun i hi => ⟨(hw _ (mem_image_of_mem _ hi)).1 i hi rfl,
    (hw _ (mem_image_of_mem _ hi)).2⟩⟩

theorem common (hb : Covered T b z r) (hc : Covered T c z s) :
    (T.image fun i => (b i,c i)).card ≤ (T.image b).card*s + (T.image c).card*r := by
  obtain ⟨w,hw⟩ := minima T b z
  obtain ⟨v,hv⟩ := minima T c z
  choose X hX heX using hb
  choose Y hY heY using hc
  let A := (T.image b).biUnion fun j => (Y (w j)).image (fun k => (j,k))
  let B := (T.image c).biUnion fun k => (X (v k)).image (fun j => (j,k))
  have ha : A.card ≤ (T.image b).card*s := by
    rw [←smul_eq_mul,←sum_const]
    exact card_biUnion_le.trans (sum_le_sum (fun j _ => card_image_le.trans (hY _)))
  have hb' : B.card ≤ (T.image c).card*r := by
    rw [←smul_eq_mul,←sum_const]
    exact card_biUnion_le.trans (sum_le_sum (fun j _ => card_image_le.trans (hX _)))
  refine le_trans (card_le_card ?_) ((card_union_le A B).trans (Nat.add_le_add ha hb'))
  apply image_subset_iff.mpr
  intro i hi
  obtain ⟨h₁,j,hj,hj',hj''⟩ := hw i hi
  obtain ⟨h₂,k,hk,hk',hk''⟩ := hv i hi
  rcases le_total (v (c i)) (w (b i)) with h|h
  · have ht := heY (w (b i)) k hk i hi hk' (hk''.le.trans h) h₁
    rw [hk'] at ht
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨_,mem_image_of_mem _ hi,mem_image_of_mem (fun k => (b i,k)) ht⟩)
  have ht := heX (v (c i)) j hj i hi hj' (hj''.le.trans h) h₂
  rw [hj'] at ht
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨_,mem_image_of_mem _ hi,mem_image_of_mem (fun j => (j,c i)) ht⟩)

theorem bins_le (hx : ∀ i ∈ T, x i ∈ U) (_hl : 0 < L) :
    (T.image fun i => bin U L (x i)).card ≤ U.card/L+1 := by
  rw [←card_range (U.card/L+1)]
  apply card_le_card
  apply image_subset_iff.mpr
  intro i hi
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (rank_lt (hx i hi)).le))

def box (U V : Finset ℝ) (L K : ℕ) (p : Pt) := (bin U L p.1,bin V K p.2)

theorem bridge (hx : ∀ i ∈ T, x i ∈ U) (hy : ∀ i ∈ T, y i ∈ V)
    (hl : 0 < L) (hk : 0 < K) (h₁ : Curve T x z) (h₂ : Curve T y z)
    (hn : ∀ w, ∃ i ∈ T, z i ≠ w) :
    ((T.image fun i => (x i,y i)).image (box U V L K)).card ≤
      (U.card/L+1)*4 + (V.card/K+1)*4 := by
  rw [image_image]
  exact (common (h₁.cover hn U L) (h₂.cover hn V K)).trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (bins_le hx hl)) (Nat.mul_le_mul_right _ (bins_le hy hk)))

theorem trace {S : Finset Pt} (hs : S ⊆ U ×ˢ V) (hl : 0 < L) (hk : 0 < K)
    (hc : Curve S Prod.fst Prod.snd) :
    (S.image (box U V L K)).card ≤ U.card/L+1 + (V.card/K+1)*4 := by
  have hx : ∀ i ∈ S, i.1 ∈ U := fun i hi => (mem_product.mp (hs hi)).1
  have hy : ∀ i ∈ S, i.2 ∈ V := fun i hi => (mem_product.mp (hs hi)).2
  by_cases hn : ∀ w, ∃ i ∈ S, i.2 ≠ w
  · exact (common (hc.cover hn U L) (identity S Prod.snd V K)).trans
      (Nat.add_le_add (by rw [mul_one];exact bins_le hx hl)
        (Nat.mul_le_mul_right _ (bins_le hy hk)))
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  have hi : S.image (box U V L K) ⊆
      (S.image fun i => bin U L i.1).image (fun j => (j,bin V K w)) := by
    apply image_subset_iff.mpr
    intro i h
    refine mem_image.mpr ⟨bin U L i.1,mem_image.mpr ⟨i,h,rfl⟩,?_⟩
    exact Prod.ext rfl (congrArg (bin V K) (hw i h).symm)
  exact ((card_le_card hi).trans (card_image_le.trans (bins_le hx hl))).trans (Nat.le_add_right ..)

end Strips

end Directions
