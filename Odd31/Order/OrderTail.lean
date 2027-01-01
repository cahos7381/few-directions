/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderAsym
public import Odd31.Order.OrderScore
public import Odd31.Segments.SystemTripod

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! Matching scores for exactly one pair in the asymmetric list. -/

open ShortAsym

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem value1 : measure asym1 (signed 1) = 19788 := by decide +kernel
theorem value2 : measure asym2 (signed 5) = 22432 := by decide +kernel
theorem value3 : measure asym3 (signed 2) = 141452 := by decide +kernel
theorem value4 : measure asym4 (signed 5) = 627840 := by decide +kernel
theorem value5 : measure asym5 (signed 5) = 2264784 := by decide +kernel
theorem value7 : measure asym7 (signed 3) = 2188956 := by decide +kernel

def tailTags : List ℤ := [19788,22432,141452,627840,2264784,2264784,2188956]

theorem asymmetric_scores : asymmetric.map score = tailTags := by
  have he := invariant order_tripods
  have h1 := (exact_score asym1_ok (by decide +kernel)).symm.trans value1
  have h2 := (exact_score asym2_ok (by decide +kernel)).symm.trans value2
  have h3 := (exact_score asym3_ok (by decide +kernel)).symm.trans value3
  have h4 := (exact_score asym4_ok (by decide +kernel)).symm.trans value4
  have h5 := (exact_score asym5_ok (by decide +kernel)).symm.trans value5
  have h7 := (exact_score asym7_ok (by decide +kernel)).symm.trans value7
  simp only [asymmetric,List.map_cons,List.map_nil,←he,h1,h2,h3,h4,h5,h7,tailTags]

end OrderTypes

end Directions.Critical
