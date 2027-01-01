/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderRecover

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

namespace Rows

open Complex

/-! The two reduced rows with three points on each level have nine
points in total. Their ordinary order types are already different. -/

def nine (b : ℤ) : Spec :=
  (1,[[⟨1,0,0,0,b⟩],[⟨0,0,1,0,1⟩],[⟨1,0,1,0,1⟩],[⟨2,0,1,0,1⟩]])

theorem nine_ok (b : ℤ) {m n : ℕ} (ht : m+n=1) (he : halves m n = {1/(b:ℝ)}) :
    Enumerates (sequence (nine b)) (V.eval 1) (rowModel 3 m n) := by
  refine ⟨?_,by rw [rows_card,ht];rfl⟩
  have h0 : V.eval 1 ⟨0,0,0,0,1⟩ = 0 := by apply Complex.ext <;> simp [V.eval]
  have hh : V.eval 1 ∘ V.neg = Neg.neg ∘ V.eval 1 := funext (V.neg_eval 1)
  rw [sequence,List.map_cons,List.map_append,List.toFinset_cons,List.toFinset_append,h0,
    List.map_map,hh,←List.map_map,List.toFinset_map Neg.neg]
  change doubled (((nine b).2.flatten.map (V.eval 1)).toFinset) =
    doubled (arm (halves m n) ∪ row 3)
  apply congrArg doubled
  have hl : (nine b).2.flatten.map (V.eval 1) =
      [(1/(b:ℝ)) • (1:ℂ),spoke 0,spoke 1,spoke 2] := by
    norm_num [nine,V.eval,Complex.ext_iff,spoke]
  rw [hl,he]
  have hr : row 3 = {spoke 0,spoke 1,spoke 2} := by
    ext x
    simp [row,show range 3 = {0,1,2} by decide]
  ext x
  simp [arm,hr,or_left_comm]

theorem integer_score : score (rowModel 3 1 0) = 183376 := by
  have hh : halves 1 0 = {1/((1:ℤ):ℝ)} := by simp [halves]
  rw [←exact_score (nine_ok 1 rfl hh) (by decide +kernel)]
  decide +kernel

theorem half_score : score (rowModel 3 0 1) = 155416 := by
  have hh : halves 0 1 = {1/((2:ℤ):ℝ)} := by simp [halves]
  rw [←exact_score (nine_ok 2 rfl hh) (by decide +kernel)]
  decide +kernel

theorem nine_distinct : ¬ SameOrder (rowModel 3 1 0) (rowModel 3 0 1) := by
  intro h
  have he := invariant h
  rw [integer_score,half_score] at he
  contradiction

end Rows

end OrderTypes

end Directions.Critical
