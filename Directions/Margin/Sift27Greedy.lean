module

public import Directions.Margin.Sift27Basic

/-!
# Greedy separation with priority on a finite set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {α : Type*}

/-- Each discarded object conflicts with a retained object of no greater priority. -/
theorem greedy (S : Finset α) (priority : α → ℝ) (conflict : α → α → Prop)
    (symm : ∀ x y, conflict x y → conflict y x) :
    ∃ K ⊆ S, (∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ conflict x y) ∧
      ∀ x ∈ S, x ∉ K → ∃ y ∈ K, priority y ≤ priority x ∧ conflict x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image priority hS
    let T := S.filter fun x => x ≠ p ∧ ¬conflict x p
    have ht : T ⊆ S := filter_subset _ _
    have hn : p ∉ T := by simp [T]
    obtain ⟨K,hK,hsep,hcov⟩ := ih T ⟨ht, fun h => hn (h hp)⟩
    refine ⟨insert p K, insert_subset hp (hK.trans ht), ?_, ?_⟩
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact fun h => (mem_filter.mp (hK hy')).2.2 (symm _ _ h)
      · exact (mem_filter.mp (hK hx')).2.2
      · exact hsep x hx' y hy' hne
    · intro x hx hxK
      by_cases h : conflict x p
      · exact ⟨p,mem_insert_self ..,hmin x hx,h⟩
      have hne : x ≠ p := fun he => hxK (mem_insert.mpr (.inl he))
      obtain ⟨y,hy,hle,hyx⟩ := hcov x (mem_filter.mpr ⟨hx,hne,h⟩)
        (fun h => hxK (mem_insert_of_mem h))
      exact ⟨y,mem_insert_of_mem hy,hle,hyx⟩

theorem pick_points (P : Finset ℂ) (r : ℂ → ℝ) :
    ∃ A ⊆ P, (∀ x ∈ P \ A, ∀ y ∈ P \ A, x ≠ y → r x < ‖y-x‖) ∧
      ∀ p ∈ A, ∃ s ∈ P \ A, ‖s-p‖ ≤ r p := by
  obtain ⟨K,hK,hs,hc⟩ := greedy P r (fun x y => ‖y-x‖ ≤ max (r x) (r y))
    (fun x y h => by simpa only [norm_sub_rev x y, max_comm (r y) (r x)] using h)
  refine ⟨P \ K,sdiff_subset,?_⟩
  rw [Finset.sdiff_sdiff_eq_self hK]
  constructor
  · intro x hx y hy hne
    exact lt_of_le_of_lt (le_max_left _ _) (not_le.mp (hs _ hx _ hy hne))
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨s,hs,hl,he⟩ := hc p h₁ h₂
    exact ⟨s,hs,by simpa only [max_eq_left hl] using he⟩

end Directions.BandGap.Sift
