/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.DuoInverse

/-!
# The conic found on one side has a nondegenerate full trace
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Duo

open Complex Corners Grid Views Views.Spread Dilations Observers

variable {X Y U P A : Finset ℂ} {x y d : ℂ} {f g : ℂ → ℂ}
  {E F : Finset (ℂ × ℂ)} {K B T C : ℕ}

theorem sub_conic (h : OnConic X) (hs : U ⊆ X) : OnConic U := by
  obtain ⟨a,b,c,d,e,f,hn,he⟩ := h
  exact ⟨a,b,c,d,e,f,hn,fun _ h' => he _ (hs h')⟩

theorem full_general (hf : Full P U) (hg : General A) (ha : A ⊆ U) (hn : 11 ≤ A.card) :
    General U := by
  intro x hx y hy z hz hxy hxz hyz hc
  let S := ({x,y,z} : Finset ℂ)
  have hs : S ⊆ U := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hb : LineBound (A ∪ S) 5 := by
    intro W hw hl
    have h₁ : (W ∩ A).card ≤ 2 :=
      LineBound.of_general hg _ inter_subset_right
        (hl.subset (coe_subset.mpr inter_subset_left))
    have h₂ : S.card ≤ 3 := by simp [S,hxy,hxz,hyz]
    have hu : W ⊆ (W ∩ A) ∪ S := by
      intro p hp
      rcases mem_union.mp (hw hp) with h|h
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,h⟩)
      exact mem_union_right _ h
    exact ((card_le_card hu).trans (card_union_le ..)).trans (Nat.add_le_add h₁ h₂)
  have hu := hb.general_of_conic (sub_conic hf.conic (union_subset ha hs))
    (lt_of_lt_of_le (show 2*5 < A.card by omega) (card_le_card subset_union_left))
  exact hu x (mem_union_right _ (by simp [S])) y (mem_union_right _ (by simp [S]))
    z (mem_union_right _ (by simp [S])) hxy hxz hyz hc

theorem Gift.trace (h : Gift X Y E T C) (hy : Y ⊆ P) (ht : 11*C < T) :
    (∃ d, T ≤ C*(Rich.parallel E d).card) ∨
      ∃ U, Full P U ∧ General U ∧ T ≤ C*(Y ∩ U).card := by
  rcases h with ⟨d,A,hA,hn,_⟩|⟨x,_,A,hA,hg,ho,hn⟩
  · exact Or.inl ⟨d,hn.trans (Nat.mul_le_mul_left _ (card_le_card hA))⟩
  have hs : OnConic A := sub_conic ho (subset_insert ..)
  obtain ⟨U,hU,h₀⟩ := Observers.extend (hA.trans hy) hs
  have ha : 11 ≤ A.card := by
    rw [mul_comm] at ht
    exact (Nat.lt_of_mul_lt_mul_left (ht.trans_le hn)).le
  exact Or.inr ⟨U,hU,full_general hU hg h₀ ha,
    hn.trans (Nat.mul_le_mul_left _ (card_le_card (subset_inter hA h₀)))⟩

end Directions.BandGap.Lift.Duo
