module

public import Addenda.Configurations.WitnessModel

/-!
# Exhaustive modular test of all vertex pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

def candidates : List (ℕ × ℕ) :=
  [(0,0),(0,60),(7,46),(21,18),(21,28),(25,18),(25,28),(29,16),(33,34),(43,8),(47,6),(60,0),(60,60),(73,114),(77,112),(87,86),(91,104),(95,92),(95,102),(99,92),(99,102),(113,74)]

def representatives : List ℕ :=
  [0,7,21,29,33,43,47,73,77,87,91,95,113]

def test (a b i j : ℕ) : Bool :=
  row 3 a b i j % 298801 == row 3 b a j i % 298801

def matchesList : List (ℕ × ℕ) :=
  (List.range 120).flatMap fun i =>
    ((List.range 120).filter (test 28 25 i)).map (i,·)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem table : matchesList = candidates := by decide +kernel

theorem necessary (hz : IsPrimitiveRoot z 120) (hi : i < 120) (hj : j < 120)
    (he : row z 28 25 i j = row z 25 28 j i) : (i,j) ∈ candidates := by
  rw [←table,matchesList]
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,beq_iff_eq.mpr (detect hz he)⟩,rfl⟩⟩

theorem distinct (hz : IsPrimitiveRoot z 120) (hi : i ∈ representatives)
    (hj : j ∈ representatives) (he : row z 28 28 i j = row z 28 28 j i) : i = j := by
  have ht : representatives.all (fun i => representatives.all (fun j =>
      decide (test 28 28 i j = true → i = j))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ht i hi) j hj)
    (beq_iff_eq.mpr (detect hz he))

end PolygonTest

end Directions
