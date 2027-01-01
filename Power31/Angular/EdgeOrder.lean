/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.EntropyRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- Sorting all individual items without imposing a second order within ties.
Extend the last value to every unused index. -/
theorem ordered_list {α : Type*} (F : α → ℕ) {s : Finset α} (hs : s.Nonempty) :
    ∃ f : ℕ → α, (∀ i, f i ∈ s) ∧ Monotone (fun i => F (f i)) ∧
      Set.BijOn f ↑(range s.card) ↑s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨x,hx,hm⟩ := exists_max_image s F hs
    let u := s.erase x
    have he : insert x u = s := insert_erase hx
    have hc : s.card = u.card+1 := by
      have := card_erase_add_one hx
      exact this.symm
    rcases u.eq_empty_or_nonempty with hu|hu
    · rw [hu,insert_empty_eq] at he
      subst s
      refine ⟨fun _ => x,fun i => mem_singleton_self _,monotone_const,?_,?_,?_⟩
      · intro i _
        exact mem_singleton_self _
      · intro i hi j hj _
        simp only [card_singleton,mem_coe,mem_range] at hi hj
        omega
      intro y hy
      exact ⟨0,by simp,(mem_singleton.mp hy).symm⟩
    obtain ⟨f,hf,hm',hb⟩ := ih u (erase_ssubset hx) hu
    have hne : ∀ i, f i ≠ x := fun i => (mem_erase.mp (hf i)).1
    let g := fun i => if i < u.card then f i else x
    have hg : ∀ i, g i ∈ s := by
      intro i
      unfold g
      split
      · exact (mem_erase.mp (hf i)).2
      exact hx
    refine ⟨g,hg,?_,fun i _ => hg i,?_,?_⟩
    · intro i j hij
      by_cases h : j < u.card
      · simpa only [g,ite_eq_left h,ite_eq_left (hij.trans_lt h)] using hm' hij
      change F (g i) ≤ F (g j)
      rw [show g j = x from ite_eq_right h]
      exact hm _ (hg i)
    · intro i hi j hj e
      simp only [mem_coe,mem_range,hc] at hi hj
      unfold g at e
      split at e <;> split at e
      · exact hb.injOn (show i ∈ range u.card by rwa [mem_range])
          (show j ∈ range u.card by rwa [mem_range]) e
      · exact False.elim (hne i e)
      · exact False.elim (hne j e.symm)
      omega
    intro y hy
    by_cases h : y = x
    · exact ⟨u.card,mem_range.mpr (by omega),by simp [g,h]⟩
    obtain ⟨i,hi,hi'⟩ := hb.surjOn (mem_erase.mpr ⟨h,hy⟩)
    have hi'' := mem_range.mp hi
    exact ⟨i,mem_range.mpr (by omega),by simpa [g,hi''] using hi'⟩

end Directions.BandGap.Lift.Polar
