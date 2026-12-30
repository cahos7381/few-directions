module

public import Addenda.Configurations.StepRoot

/-!
# Sharp upper bound at every other centre in the odd case
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem step_bound (hh : Odd h) (hc : c ≠ 0)
    (hs : P ∪ negs Q ⊆ insert 0 (Directions.roots h) ∪ T) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤ T.card+1 := by
  classical
  let t := -(c+c)
  have ht : t ≠ 0 := by
    unfold t
    rw [neg_ne_zero,← two_mul]
    exact mul_ne_zero two_ne_zero hc
  have hu : P ∩ Q.image (fun y => c+c-y) ⊆ reaches t (insert 0 (Directions.roots h) ∪ T) := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    apply mem_filter.mpr
    refine ⟨hs (mem_union_left _ hp),1,by decide,hs (mem_union_right _ ?_)⟩
    rw [one_smul,mem_negs,show -(c+c-y+t) = y by unfold t;abel]
    exact hy
  have := card_le_card hu
  have := odd_reaches hh ht
  have := reaches_union (insert 0 (Directions.roots h)) T ht
  omega

theorem Layers.spread (l : Layers A B h 1 (-1)) (P Q : Finset ℂ) :
    P ∪ negs Q ⊆ insert 0 (Directions.roots h) ∪ folded P Q A B := by
  intro x hx
  by_cases hz : x = 0
  · subst x
    exact mem_union_left _ (mem_insert_self ..)
  rcases mem_union.mp hx with hp|hq
  · by_cases ha : x ∈ A
    · exact mem_union_left _ (mem_insert_of_mem (l.roots ha))
    exact mem_union_right _ (mem_union_left _ (mem_erase.mpr ⟨hz,mem_sdiff.mpr ⟨hp,ha⟩⟩))
  by_cases hb : x ∈ negs B
  · exact mem_union_left _ (mem_insert_of_mem (l.negative hb))
  rw [mem_negs] at hq hb
  exact mem_union_right _ (mem_union_right _ (mem_negs.mpr
    (mem_erase.mpr ⟨neg_ne_zero.mpr hz,mem_sdiff.mpr ⟨hq,hb⟩⟩)))

theorem Near.odd_other (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (hc : c ≠ 0) :
    (P ∩ Q.image (fun y => c+c-y)).card ≤ D := by
  have ht := step_bound hh hc (l.spread P Q)
  rw [a.fold_card l hh] at ht
  have := a.two
  omega

theorem Near.other_pull (F : PlaneMap) (a : Near (P.image F) (Q.image F) A B n D C₀)
    (l : Layers A B h 1 (-1)) (hh : Odd h) :
    ∀ c : ℂ, c ≠ F.symm 0 → (P ∩ Q.image (fun y => c+c-y)).card ≤ D := by
  intro c hc
  rw [← turn_image F]
  exact a.odd_other l hh (fun h => hc ((F.symm_apply_apply c).symm.trans (congrArg F.symm h)))

end Duo

end Directions
