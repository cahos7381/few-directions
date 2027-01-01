/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemTwoMissing
public import Atlas31.Models.AtlasSpecs

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An obstruction forcing the omission of two directions. -/

namespace System

open Atlas

namespace Double

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def q : Spec := specs[23]'(by rw [specs_length];decide)

def row1 := strokes q [(3,13),(4,15),(0,5),(6,15),(1,5),(1,7),(0,1),(1,3),(2,15),(0,7),(0,3)]

def row2 := strokes q [(2,11),(2,15),(6,15),(0,6),(1,5),(0,2),(1,7),(1,3),(4,15),(0,7),(0,3)]

def row3 := strokes q [(2,11),(3,13),(4,15),(0,5),(0,2),(3,5),(1,15),(0,1),(0,6),(1,7)]

def row4 := strokes q [(2,11),(0,2),(2,15),(3,13),(0,5),(1,15),(3,5),(0,1),(0,6),(6,15)]

private theorem block1 : blocked q.1 (vectors q) row1 = true := by decide +kernel

private theorem block2 : blocked q.1 (vectors q) row2 = true := by decide +kernel

private theorem block3 : blocked q.1 (vectors q) row3 = true := by decide +kernel

private theorem block4 : blocked q.1 (vectors q) row4 = true := by decide +kernel

private theorem sep : disjointLabels q.1 row1 [row2,row3,row4] = true := by decide +kernel

theorem upper {m : ℕ} (h : HasSize (Atlas.model q) m) :
    m+2 ≤ (lines (Atlas.model q)).card := by
  refine h.missing_two block1 ?_ sep
  intro R hR
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl
  · exact block2
  · exact block3
  exact block4

end Double

end System


end Directions.Critical
