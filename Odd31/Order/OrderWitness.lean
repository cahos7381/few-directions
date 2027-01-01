/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderPairs
public import Odd31.Order.OrderTail
public import Atlas31.Assembly.SporadicList

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! The asymmetric list adds one equal pair, in its fifth and sixth positions. -/

def allTies := symmetricTies ++ [(114,115)]

theorem ordered_ties : ∀ u ∈ allTies, SameOrder (board sporadics u.1) (board sporadics u.2) := by
  intro u hu
  rcases List.mem_append.mp hu with hs|ha
  · exact witnessed_sound (L:=asymmetric) (List.all_eq_true.mp symmetric_witnesses _ hs)
  obtain rfl := List.mem_singleton.mp ha
  change SameOrder (board sporadics 114) (board sporadics 115)
  rw [board,board,sporadics,List.getElem?_append_right (by rw [catalogue_length];decide :
    catalogue.length ≤ 114),List.getElem?_append_right (by rw [catalogue_length];decide :
    catalogue.length ≤ 115),catalogue_length]
  exact order_tripods

theorem distinguish_from (S : List ℤ) (hs : catalogue.map score = S)
    (ht : ties (S ++ tailTags) = allTies) : Distinguished sporadics := by
  apply distinguished (U:=S ++ tailTags)
  · rw [sporadics,List.map_append,hs,asymmetric_scores]
  rw [ht]
  exact ordered_ties

end OrderTypes

end Directions.Critical
