/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderWitness
public import Odd31.Order.OrderTags

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem all_ties : ties (tags ++ tailTags) = allTies := by decide +kernel
theorem tags_card : tags.toFinset.card = 103 := by decide +kernel
theorem tailTags_card : tailTags.toFinset.card = 6 := by decide +kernel
theorem combined_card : (tags ++ tailTags).toFinset.card = 109 := by decide +kernel

theorem sporadics_distinguished : Distinguished sporadics :=
  distinguish_from tags catalogue_scores all_ties

theorem catalogue_distinguished : Distinguished catalogue :=
  fun P hp Q hq => sporadics_distinguished P (List.mem_append_left _ hp) Q (List.mem_append_left _ hq)

theorem asymmetric_distinguished : Distinguished asymmetric :=
  fun P hp Q hq => sporadics_distinguished P (List.mem_append_right _ hp) Q (List.mem_append_right _ hq)

end OrderTypes

open OrderTypes

theorem sporadics_same_order {P Q : Finset ℂ} (hp : P ∈ sporadics) (hq : Q ∈ sporadics) :
    SameOrder P Q ↔ score P = score Q :=
  ⟨invariant,sporadics_distinguished P hp Q hq⟩

theorem catalogue_order_count : (Atlas.catalogue.map orderType).toFinset.card = 103 := by
  rw [OrderTypes.count catalogue_distinguished,catalogue_scores,tags_card]

theorem asymmetric_order_count : (asymmetric.map orderType).toFinset.card = 6 := by
  rw [OrderTypes.count asymmetric_distinguished,asymmetric_scores,tailTags_card]

theorem sporadics_order_count : (sporadics.map orderType).toFinset.card = 109 := by
  rw [OrderTypes.count sporadics_distinguished,sporadics,List.map_append,catalogue_scores,
    asymmetric_scores,combined_card]

end Directions.Critical
