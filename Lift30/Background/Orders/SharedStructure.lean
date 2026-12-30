module

public import Lift30.Background.Orders.SharedBranches

/-!
# The three relative configurations and reflection in the original plane
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.rim (a : Near P Q A B n D C₀) :
    P.filter C₀ = A := by
  ext x
  rw [mem_filter]
  refine ⟨fun ⟨hx,he⟩ => ?_,fun hx => ⟨a.left hx,a.main.onCurve _ (mem_union_left _ hx)⟩⟩
  by_contra hn
  exact a.main.offCurve _ (a.missing (mem_sdiff.mpr ⟨hx,hn⟩)) he

theorem Near.full (a : Near P Q A B n D C₀) (l : Layers A B h 1 v)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    0 ∈ P ∪ Q ∧ SymmetricAtZero ((P ∪ Q) \ (A ∪ B)) ∧ Layers A B h 1 (-1) := by
  have := a.two
  obtain ⟨hz,hf,_⟩ := a.main.full (by omega)
  have ht := (mem_sdiff.mp hz).1
  exact ⟨ht,hf,l.align (a.at_zero l ht)⟩

theorem Near.trichotomy (a : Near P Q A B n D C₀) (l : Layers A B h 1 v) :
    (Even h ∧ B ⊆ roots h ∧ 2 ≤ (P ∩ Q).card ∧
      n + (D*n - (crossCodes P Q).card) + 5*(D-1) ≤ (P ∩ Q).card + 30*(D-1)^2+2) ∨
    (Odd h ∧ negs B ⊆ roots h ∧ P ∩ Q ⊆ {0} ∧
      n+7 ≤ (P ∩ negs Q).card + 29*(D-1) ∧
      (D-1) * unmatched P Q + 8*(D-1) + (D*n - (crossCodes P Q).card) ≤ 29*(D-1)^2+1) ∨
    (Even h ∧ v^h ≠ 1 ∧ 0 ∉ P ∪ Q ∧ Disjoint P Q ∧
      (A ∪ B).card+2*(D-1) = (P ∪ Q).card ∧
      SymmetricAtZero (P \ A) ∧ SymmetricAtZero (Q \ B)) := by
  by_cases ht : (1:ℂ)^h = (-v)^h
  · have f := l.align ht
    rcases Nat.even_or_odd h with hh|hh
    · obtain ⟨h₁,h₂⟩ := a.close f hh
      refine .inl ⟨hh,?_,h₂,h₁⟩
      intro x hx
      rw [mem_roots l.pos,f.swap.pow hx,hh.neg_one_pow]
    obtain ⟨h₁,h₂⟩ := a.matching f hh
    exact .inr (.inl ⟨hh,f.negative,a.odd_inter l hh,h₂,h₁⟩)
  obtain ⟨hh,hz,hd,hg⟩ := a.separate l ht
  refine .inr (.inr ⟨hh,?_,hz,hd,?_,hg,
    (a.swap.separate l.swap (fun he => ht (opposite_flip he))).2.2.2⟩)
  · rw [hh.neg_pow,one_pow] at ht
    exact fun h => ht h.symm
  apply Nat.le_antisymm a.near
  by_contra! hu
  exact hz (mem_sdiff.mp (a.main.full hu).1).1

theorem mirror_image (F : PlaneMap) (P Q : Finset ℂ) :
    (P.image F ∩ negs (Q.image F)).card =
      (P ∩ Q.image (fun x => F.symm 0 + F.symm 0 - x)).card := by
  rw [←card_image_of_injective (P.image F ∩ negs (Q.image F)) F.symm.injective,
    image_inter _ _ F.symm.injective,image_affine_symm,negs,image_image,image_image]
  have he : ((F.symm ∘ (-·)) ∘ F) = (fun x => F.symm 0 + F.symm 0 - x) := by
    funext x
    have ht := affine_linear F.symm (F x)
    rw [F.symm_apply_apply] at ht
    simp only [Function.comp_apply,affine_linear F.symm (-(F x)),map_neg]
    linear_combination ht
  rw [he]

theorem pull_large (F : PlaneMap) (a : Near (P.image F) (Q.image F) A B n D C₀)
    (he : ∀ U ⊆ P ∪ Q, OnConic U → U.card+(2*D-1) ≤ (P ∪ Q).card) :
    (A ∪ B).card+(2*D-1) ≤ (P.image F ∪ Q.image F).card := by
  have hs := image_mono F.symm a.main.sub
  rw [←image_union,image_affine_symm] at hs
  have hc := he _ hs (a.main.conic.image_affine F.symm)
  rwa [←image_union,card_image_of_injective _ F.injective,
    ←card_image_of_injective (A ∪ B) F.symm.injective]

end Duo

end Directions
