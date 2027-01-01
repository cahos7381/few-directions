/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemDouble

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Optimal partial systems in the four exceptional classes. -/

namespace System

open Atlas

namespace Lower

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def q13 : Spec := specs[13]'(by rw [specs_length];decide)

def list13 : List Index :=
  [(0,6),(1,9),(1,7),(4,13),(1,13),(0,2),(1,12),(1,11),(4,5),(3,11),(0,7),(1,14),(0,1)]

theorem test13 : witness q13.1 (vectors q13) (strokes q13 list13) = true := by
  decide +kernel

theorem size13 : HasSize (Atlas.model q13) 13 := HasSize.model (L:=list13) test13

def list23 : List Index :=
  [(8,3),(5,3),(7,14),(7,1),(12,11),(11,2),(0,15),(0,13),(0,14),(0,1),(3,13),(4,15),(15,1),(15,2)]

theorem test23 : witness Double.q.1 (vectors Double.q) (strokes Double.q list23) = true := by
  decide +kernel

theorem size23 : HasSize (Atlas.model Double.q) 14 := HasSize.model (L:=list23) test23

def q41 : Spec := specs[41]'(by rw [specs_length];decide)

def list41 : List Index :=
  [(0,10),(10,19),(12,20),(19,21),(0,11),(1,11),(0,13),(0,12),(5,12),(0,15),(12,16),(7,16),(8,16),(4,12),(0,8),(9,17),(9,12),(9,15),(4,14),(1,13),(8,12)]

theorem test41 : witness q41.1 (vectors q41) (strokes q41 list41) = true := by
  decide +kernel

theorem size41 : HasSize (Atlas.model q41) 21 := HasSize.model (L:=list41) test41

def q89 : Spec := specs[89]'(by rw [specs_length];decide)

def list89 : List Index :=
  [(0,2),(0,5),(0,6),(14,15),(12,15),(2,11),(3,16),(6,15),(13,15),(3,13),(2,3),(1,3),(1,7),(3,4),(1,6)]

theorem test89 : witness q89.1 (vectors q89) (strokes q89 list89) = true := by
  decide +kernel

theorem size89 : HasSize (Atlas.model q89) 15 := HasSize.model (L:=list89) test89

end Lower

end System


end Directions.Critical
