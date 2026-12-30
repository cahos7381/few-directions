/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleGather

/-!
# One-sided angular density with both boundary labels included
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {ι : Type*} {s : Finset ι} {F : ι → ℕ}

def leftRare (M q : ℕ) (s : Finset ι) (T : ι → ℕ) :=
  s.filter fun i => ∃ d < M, d ≤ T i ∧
    q*(s.filter fun j => T j ∈ Icc d (T i)).card < (Icc d (T i)).card

theorem leftRare_bound (ht : ∀ i ∈ s, F i < M) (q : ℕ) :
    q*(leftRare M q s F).card ≤ M := by
  let U := leftRare M q s F
  have h₁ (i : ι) (hi : i ∈ U) : ∃ d : ℕ, d < M ∧ d ≤ F i ∧
      q*(s.filter fun j => F j ∈ Icc d (F i)).card < (Icc d (F i)).card := by
    exact (mem_filter.mp hi).2
  choose! d hd using h₁
  let I := fun i => Icc (d i) (F i)
  have h₂ (V : Finset ι) (hv : V ⊆ U) : q*V.card ≤ (V.biUnion I).card := by
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      rcases V.eq_empty_or_nonempty with h|h
      · simp [h]
      obtain ⟨i,hi,hm⟩ := exists_max_image V F h
      let W := V.filter fun j => F j ∈ I i
      obtain ⟨_,hdi,hq⟩ := hd i (hv hi)
      have hw : W ⊆ V := filter_subset ..
      have hn : W.Nonempty := ⟨i,mem_filter.mpr ⟨hi,mem_Icc.mpr ⟨hdi,le_rfl⟩⟩⟩
      have h₃ := ih _ (sdiff_ssubset hw hn) (sdiff_subset.trans hv)
      have h₄ : Disjoint (I i) ((V \ W).biUnion I) := by
        apply disjoint_left.mpr
        intro u hu hu'
        obtain ⟨j,hj,huj⟩ := mem_biUnion.mp hu'
        obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
        have hm' := hm _ hj
        obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
        obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp huj
        exact hj' (mem_filter.mpr ⟨hj,mem_Icc.mpr ⟨hu₁.trans hj₂,hm'⟩⟩)
      have h₅ : I i ∪ ((V \ W).biUnion I) ⊆ V.biUnion I :=
        union_subset (fun _ hu => mem_biUnion.mpr ⟨i,hi,hu⟩)
          (biUnion_subset_biUnion_of_subset_left I sdiff_subset)
      have hs : V ⊆ s := hv.trans (filter_subset ..)
      have h₆ : q*W.card ≤ (I i).card :=
        (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hs))).trans hq.le
      apply le_trans _ (card_le_card h₅)
      rw [card_union_of_disjoint h₄,←card_sdiff_add_card_eq_card hw,mul_add,add_comm]
      exact Nat.add_le_add h₆ h₃
  have h₃ : U.biUnion I ⊆ range M := by
    apply biUnion_subset.mpr
    intro i hi u hu
    have h₄ := (mem_Icc.mp hu).2
    exact mem_range.mpr (h₄.trans_lt (ht i (mem_filter.mp hi).1))
  exact (h₂ U (Subset.refl _)).trans ((card_le_card h₃).trans_eq (card_range _))

def rightRare (M q : ℕ) (s : Finset ι) (T : ι → ℕ) :=
  s.filter fun i => ∃ d < M, T i ≤ d ∧
    q*(s.filter fun j => T j ∈ Icc (T i) d).card < (Icc (T i) d).card

theorem rightRare_bound (_ht : ∀ i ∈ s, F i < M) (q : ℕ) :
    q*(rightRare M q s F).card ≤ M := by
  let U := rightRare M q s F
  have h₁ (i : ι) (hi : i ∈ U) : ∃ d : ℕ, d < M ∧ F i ≤ d ∧
      q*(s.filter fun j => F j ∈ Icc (F i) d).card < (Icc (F i) d).card := by
    exact (mem_filter.mp hi).2
  choose! d hd using h₁
  let I := fun i => Icc (F i) (d i)
  have h₂ (V : Finset ι) (hv : V ⊆ U) : q*V.card ≤ (V.biUnion I).card := by
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      rcases V.eq_empty_or_nonempty with h|h
      · simp [h]
      obtain ⟨i,hi,hm⟩ := exists_min_image V F h
      let W := V.filter fun j => F j ∈ I i
      obtain ⟨_,hdi,hq⟩ := hd i (hv hi)
      have hw : W ⊆ V := filter_subset ..
      have hn : W.Nonempty := ⟨i,mem_filter.mpr ⟨hi,mem_Icc.mpr ⟨le_rfl,hdi⟩⟩⟩
      have h₃ := ih _ (sdiff_ssubset hw hn) (sdiff_subset.trans hv)
      have h₄ : Disjoint (I i) ((V \ W).biUnion I) := by
        apply disjoint_left.mpr
        intro u hu hu'
        obtain ⟨j,hj,huj⟩ := mem_biUnion.mp hu'
        obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
        have hm' := hm _ hj
        obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
        obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp huj
        exact hj' (mem_filter.mpr ⟨hj,mem_Icc.mpr ⟨hm',hj₁.trans hu₂⟩⟩)
      have h₅ : I i ∪ ((V \ W).biUnion I) ⊆ V.biUnion I :=
        union_subset (fun _ hu => mem_biUnion.mpr ⟨i,hi,hu⟩)
          (biUnion_subset_biUnion_of_subset_left I sdiff_subset)
      have hs : V ⊆ s := hv.trans (filter_subset ..)
      have h₆ : q*W.card ≤ (I i).card :=
        (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hs))).trans hq.le
      apply le_trans _ (card_le_card h₅)
      rw [card_union_of_disjoint h₄,←card_sdiff_add_card_eq_card hw,mul_add,add_comm]
      exact Nat.add_le_add h₆ h₃
  have h₃ : U.biUnion I ⊆ range M := by
    apply biUnion_subset.mpr
    intro i hi u hu
    have h₄ := (mem_Icc.mp hu).2
    exact mem_range.mpr (h₄.trans_lt (hd i hi).1)
  exact (h₂ U (Subset.refl _)).trans ((card_le_card h₃).trans_eq (card_range _))

end Directions.BandGap.Lift.Angles
