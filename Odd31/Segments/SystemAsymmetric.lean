/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemOrder
public import Odd31.Segments.SystemTripod
public import Odd31.Segments.SystemModel
public import Odd31.Order.OrderAsym

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Positive witnesses for the seven asymmetric representatives. -/

namespace System

open Atlas OrderTypes ShortAsym

private theorem by_indices {P : Finset ℂ} {S : List V} {d : ℕ}
    (he : Enumerates S (V.eval d) P) (hc : Critical P) (L : List Index)
    (hl : S.length-1 = L.length) (hv : witness d S (L.map (decode S)) = true) :
    HasCompleteSystem P := by
  have hb : board d S = P := he.image
  rw [←hb]
  apply witness_sound hv
  rw [hb,List.length_map,←hl,he.card]
  exact hc.count

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem triangle_two : HasCompleteSystem (triangle 2) :=
  by_indices asym1_ok fano_critical
    [(0,4),(0,5),(0,6),(1,2),(1,3),(2,3)] rfl (by decide +kernel)

theorem triangle_golden : HasCompleteSystem (triangle g) :=
  by_indices asym2_ok kite_critical
    [(0,5),(4,6),(0,4),(0,6),(1,2),(2,3)] rfl (by decide +kernel)

theorem spike_system : HasCompleteSystem (spike r) :=
  by_indices asym3_ok spike_critical
    [(0,6),(5,6),(3,8),(2,3),(5,7),(2,8),(0,7),(5,8)] rfl (by decide +kernel)

theorem pentagram_system : HasCompleteSystem (pentagram g) :=
  by_indices asym4_ok pent_critical
    [(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(4,5),(2,3),(1,5),(3,4)] rfl
    (by decide +kernel)

theorem tripod_golden : HasCompleteSystem (Tripod.shape g g) :=
  by_indices asym5_ok golden.2.2.critical
    [(4,8),(8,9),(2,9),(1,10),(0,3),(4,9),(5,10),(6,9),(0,7),(2,10),(6,10),(0,11)]
    rfl (by decide +kernel)

theorem tripod_cubic : HasCompleteSystem (Tripod.shape (h*h) h) :=
  (order_tripods.hasCompleteSystem_iff golden.2.2.critical cubic.2.2.critical).mp tripod_golden

theorem tripod_last : HasCompleteSystem (Tripod.shape (k+k) k) :=
  by_indices asym7_ok last.2.2.critical
    [(0,3),(2,5),(1,6),(1,5),(2,9),(1,10),(1,9),(5,10),(6,9),(5,9),(0,7),(0,11)]
    rfl (by decide +kernel)

end System

theorem asymmetric_system {P : Finset ℂ} (h : P ∈ asymmetric) : HasCompleteSystem P := by
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact System.triangle_two
  · exact System.triangle_golden
  · exact System.spike_system
  · exact System.pentagram_system
  · exact System.tripod_golden
  · exact System.tripod_cubic
  exact System.tripod_last

end Directions.Critical
