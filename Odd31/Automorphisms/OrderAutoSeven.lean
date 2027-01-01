/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

open Complex OrderTypes.Rows

def seven : Spec := (1,[[⟨0,0,1,0,1⟩],[⟨1,0,1,0,1⟩],[⟨2,0,1,0,1⟩]])

theorem seven_ok :
    Enumerates (OrderTypes.sequence seven) (V.eval 1) (rowModel 3 0 0) := by
  refine ⟨?_,by rw [rows_card];rfl⟩
  have h0 : V.eval 1 ⟨0,0,0,0,1⟩ = 0 := by apply Complex.ext <;> simp [V.eval]
  have hh : V.eval 1 ∘ V.neg = Neg.neg ∘ V.eval 1 := funext (V.neg_eval 1)
  rw [OrderTypes.sequence,List.map_cons,List.map_append,List.toFinset_cons,List.toFinset_append,
    h0,List.map_map,hh,←List.map_map,List.toFinset_map Neg.neg]
  change doubled ((seven.2.flatten.map (V.eval 1)).toFinset) =
    doubled (arm (halves 0 0) ∪ row 3)
  apply congrArg doubled
  have hl : seven.2.flatten.map (V.eval 1) = [spoke 0,spoke 1,spoke 2] := by
    norm_num [seven,V.eval,Complex.ext_iff,spoke]
  have hr : row 3 = {spoke 0,spoke 1,spoke 2} := by
    ext x
    simp [row,show range 3 = {0,1,2} by decide]
  rw [hl,hr]
  simp [arm,halves]

end Symmetry

end Directions.Critical
