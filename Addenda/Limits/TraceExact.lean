module

public import Addenda.Limits.TraceFour

/-!
# Exact six-point traces with two external points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

theorem Complete.image (a : Complete O A) (F : PlaneMap) :
    Complete (O.image F) (A.image F) := by
  refine ⟨image_mono _ a.sub,by rw [card_image_of_injective _ F.injective];exact a.many,
    a.general.image_affine F,a.curve.image_affine F,?_⟩
  intro x hx he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  rw [←image_insert] at he
  exact mem_image_of_mem F (a.full z hz he.pull)

theorem count_le (O : Finset ℂ) (F : PlaneMap) (k : ℕ) : count O k ≤ count (O.image F) k := by
  apply card_le_card_of_injOn (fun A => A.image F)
  · intro A ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_all.mpr ((mem_all.mp ha).image F),
      (card_image_of_injective _ F.injective).trans hk⟩
  intro A _ B _ he
  simpa only [image_affine_symm] using congrArg (fun S : Finset ℂ => S.image F.symm) he

theorem count_affine (O : Finset ℂ) (F : PlaneMap) (k : ℕ) : count (O.image F) k = count O k := by
  apply le_antisymm _ (count_le O F k)
  simpa only [image_affine_symm] using count_le (O.image F) F.symm k

theorem Complete.six (a : Complete O A) (b : Complete O B) (ha : 7 ≤ A.card)
    (he : O \ A = {u,v}) (hc : B.card = 6) :
    B ∩ A ∈ quadruples A u v ∧ B = insert v (insert u (B ∩ A)) := by
  have hd : (B ∩ A).card ≤ 4 := b.pair a (by intro e;rw [e] at hc;omega)
  have hs : B \ A ⊆ O \ A := sdiff_subset_sdiff b.sub (Subset.refl _)
  have ht := card_le_card hs
  have hu : (O \ A).card ≤ 2 := by rw [he];exact card_le_two
  have hv := card_inter_add_card_sdiff B A
  have hw : B \ A = O \ A := eq_of_subset_of_card_le hs (by omega)
  have hB : B = insert v (insert u (B ∩ A)) := by
    rw [←sdiff_union_inter B A,hw,he]
    ext x
    simp
    grind
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩,?_⟩,hB⟩
  rw [←hB]
  exact b.curve

theorem Complete.six_eq (a : Complete O A) (hg : General O) (ha : 7 ≤ A.card)
    (he : O \ A = {u,v}) (huv : u ≠ v) :
    count O 6 = (quadruples A u v).card := by
  apply le_antisymm
  · apply card_le_card_of_injOn (fun B => B ∩ A)
    · intro B hb
      obtain ⟨hb,hc⟩ := mem_filter.mp hb
      exact (a.six (mem_all.mp hb) ha he hc).1
    intro B hb Y hy h
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact (a.six (mem_all.mp hb) ha he hb').2.trans
      ((congrArg (fun U => insert v (insert u U)) h).trans (a.six (mem_all.mp hy) ha he hy').2.symm)
  have hu := mem_sdiff.mp (show u ∈ O \ A by rw [he];simp)
  have hv := mem_sdiff.mp (show v ∈ O \ A by rw [he];simp)
  let f := fun X : Finset ℂ => insert v (insert u X)
  have hi (X) (hx : X ⊆ A) : f X ∩ A = X := by
    ext x
    simp only [f,mem_inter,mem_insert]
    grind
  apply card_le_card_of_injOn f
  · intro X hx
    obtain ⟨hx,he'⟩ := mem_filter.mp hx
    obtain ⟨hx,hc⟩ := mem_powersetCard.mp hx
    have hs : f X ⊆ O := insert_subset hv.1 (insert_subset hu.1 (hx.trans a.sub))
    have h₆ : (f X).card = 6 := by
      rw [show f X = _ from rfl,card_insert_of_notMem (by simp [huv.symm,show v ∉ X from
        fun h => hv.2 (hx h)] : v ∉ insert u X),card_insert_of_notMem
        (show u ∉ X from fun h => hu.2 (hx h)),hc]
    obtain ⟨B,hB,hb⟩ := exists_trace hs (hg.mono hs) (by omega) he'
    have hn : A ≠ B := by
      intro e
      exact hv.2 (e.symm ▸ hb (mem_insert_self ..))
    have hl := a.small hB hn
    rw [he] at hl
    have := show ({u,v} : Finset ℂ).card ≤ 2 from card_le_two
    exact mem_filter.mpr ⟨mem_all.mpr (by rwa [eq_of_subset_of_card_le hb (by omega)]),h₆⟩
  intro X hx Y hy hh
  exact (hi _ (mem_powersetCard.mp (mem_filter.mp hx).1).1).symm.trans
    ((congrArg (· ∩ A) hh).trans (hi _ (mem_powersetCard.mp (mem_filter.mp hy).1).1))

end Trace

end Directions
