module

public import Directions.Reduction.BranchQuotient

/-!
# One represented square gives a ratio group throughout the strict range
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Branch

open scoped Pointwise Classical
open Energy
variable {G : Type*} [CommGroup G] [DecidableEq G] {A H : Finset G} {x y z : G}
  {P : Finset ℂ} {n m h : ℕ}


theorem many (hm : 2 * (restricted A).card + 4 ≤ 3 * A.card)
    (hx : x ∈ A/A) : A.card ≤ 2 * r A x := by
  have := r_lower hx
  omega

theorem inside (hx : x ∈ A) : translate x A ⊆ insert (x*x) (restricted A) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp hz
  by_cases he : x = a
  · subst a; exact mem_insert_self ..
  exact mem_insert_of_mem (mul_mem_restricted hx ha he)

theorem bonus (hm : 2 * (restricted A).card + 4 ≤ 3 * A.card)
    (hy : y ∈ A) (hs : y*y ∈ restricted A) (hx : x ∈ A) :
    A.card + 2 ≤ 2 * r A (x/y) := by
  have ht := inside hy
  rw [insert_eq_of_mem hs] at ht
  have hu := card_le_card (union_subset (inside hx) (ht.trans (subset_insert (x*x) _)))
  have hu' := card_insert_le (x*x) (restricted A)
  have h := card_inter_add_card_union (translate x A) (translate y A)
  rw [card_translate,card_translate,r_inter] at h
  omega

theorem represented (h1 : 1 ∈ A) (hn : 4 ≤ A.card)
    (hm : 2 * (restricted A).card + 4 ≤ 3 * A.card)
    (hy : y ∈ A) (hs : y*y ∈ restricted A) :
    IsFiniteSubgroup (A/A) ∧ (A/A).card+2 < 2*A.card := by
  have hl := fun x (hx : x ∈ A/A) => many hm hx
  have hh := fun a (ha : a ∈ A) => bonus hm hy hs ha
  exact ⟨pivot_subgroup (y := y) h1 hl (fun a ha => by have := hh a ha;omega),
    pivot_dense hn hl hy hh⟩

theorem margin (h1 : 1 ∈ A) (hn : 4 ≤ A.card)
    (hm : 2 * (restricted A).card + 5 ≤ 3 * A.card) :
    IsFiniteSubgroup (A/A) ∧ (A/A).card + 2 < 2 * A.card := by
  have hl (x) (hx : x∈A/A) : A.card + 1 ≤ 2 * r A x := by
    have := r_lower hx
    omega
  exact ⟨pivot_subgroup (y := 1) h1 (fun x hx => by have := hl x hx;omega)
    (fun a ha => hl _ (div_mem_div ha h1)),div_dense h1 hn hl⟩

end Branch

end Directions
