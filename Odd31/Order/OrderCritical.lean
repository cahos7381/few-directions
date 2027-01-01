/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderAffine
public import Atlas31.SporadicMain

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- The side-count score is a complete order-type invariant for the critical
configurations outside all four infinite families. -/
theorem sporadic_order_iff {P Q : Finset ℂ} (hp : Critical P) (hf : ¬FourFamilies P)
    (hq : Critical Q) (hg : ¬FourFamilies Q) :
    SameOrder P Q ↔ OrderTypes.score P = OrderTypes.score Q :=
  (sporadic_iff.mp ⟨hp,hf⟩).same_order (sporadic_iff.mp ⟨hq,hg⟩)

theorem sporadic_order_types :
    {t | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ orderType P=t} =
      (↑(sporadics.map orderType).toFinset : Set (Quotient orderSetoid)) := by
  ext t
  simp only [Set.mem_ofPred_eq,mem_coe,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨P,hp,hf,rfl⟩
    obtain ⟨Q,hQ,F,rfl⟩ := sporadic_iff.mp ⟨hp,hf⟩
    exact ⟨_,hQ,orderType_image P F⟩
  rintro ⟨P,hp,rfl⟩
  exact ⟨P,(sporadics_valid hp).1,(sporadics_valid hp).2,rfl⟩

theorem sporadic_order_count :
    {t | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧ orderType P=t}.ncard = 109 := by
  rw [sporadic_order_types,Set.ncard_coe_finset,sporadics_order_count]

end Directions.Critical
