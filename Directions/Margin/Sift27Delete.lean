module

public import Directions.Margin.Sift27Greedy

/-!
# Deleting a subset with a retained close companion for each marked vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.BandGap.Sift

variable {P A T : Finset ℂ} {p : ℂ} {a : ℕ} {q R : ℝ}

/-- Radius at the finest scale assigned to a witness set of prescribed size. -/
def cutoff (P : Finset ℂ) (a : ℕ) (q R : ℝ) (T : Finset ℂ) : ℝ :=
  (q ^ 2) ^ (a * depth a P.card T.card) * R / 4

/-- A cluster associated with p. -/
structure Witness (P : Finset ℂ) (a : ℕ) (q R : ℝ) (p : ℂ) (T : Finset ℂ) : Prop where
  sub : T ⊆ P
  own : p ∈ T
  two : 2 ≤ T.card
  close : ∀ y ∈ T, ‖y-p‖ ≤ cutoff P a q R T

/-- A deletion comes with an original dense witness and a companion outside A.
No two retained points are as close as the cutoff of any witness at the first point. -/
structure Deletion (P A : Finset ℂ) (a : ℕ) (q R : ℝ) : Prop where
  sub : A ⊆ P
  marked : ∀ p ∈ A, ∃ T, Witness P a q R p T ∧
    ∃ s ∈ P \ A, ‖s-p‖ ≤ cutoff P a q R T
  apart : ∀ p ∈ P \ A, ∀ y ∈ P \ A, p ≠ y →
    ∀ T, Witness P a q R p T → cutoff P a q R T < ‖y-p‖

theorem best (P : Finset ℂ) (a : ℕ) (q R : ℝ) (p : ℂ) :
    ∃ r : ℝ, (∀ T, Witness P a q R p T → cutoff P a q R T ≤ r) ∧
      (0 < r → ∃ T, Witness P a q R p T ∧ cutoff P a q R T = r) := by
  let W := P.powerset.filter (Witness P a q R p)
  have hs (T) (hT : Witness P a q R p T) : T ∈ W :=
    mem_filter.mpr ⟨mem_powerset.mpr hT.sub,hT⟩
  by_cases hn : W.Nonempty
  · obtain ⟨T,hT,hmax⟩ := W.exists_max_image (cutoff P a q R) hn
    exact ⟨_,fun V hV => hmax V (hs V hV),fun _ => ⟨T,(mem_filter.mp hT).2,rfl⟩⟩
  · exact ⟨0,fun T hT => (hn ⟨T,hs T hT⟩).elim,fun h => (lt_irrefl _ h).elim⟩

theorem delete (P : Finset ℂ) (a : ℕ) (q R : ℝ) :
    ∃ A, Deletion P A a q R := by
  choose r high hit using best P a q R
  obtain ⟨A,hA,hkeep,hlost⟩ := pick_points P r
  refine ⟨A,hA,?_,?_⟩
  · intro p hp
    obtain ⟨s,hs,hclose⟩ := hlost p hp
    have hne : s ≠ p := fun h => (mem_sdiff.mp hs).2 (h.symm ▸ hp)
    obtain ⟨T,hT,ht⟩ := hit p (lt_of_lt_of_le (norm_sub_pos_iff.mpr hne) hclose)
    exact ⟨T,hT,s,hs,hclose.trans_eq ht.symm⟩
  · intro p hp y hy hne T hT
    exact (high p T hT).trans_lt (hkeep p hp y hy hne)

end Directions.BandGap.Sift
