/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniWindow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z : ℂ}

theorem window_negative (C : IndexedSpokes) (l : ℤ) (i : ℕ) :
    C.window l (i+C.s) = -C.window l i := by
  rw [window,Nat.cast_add,←add_assoc,C.turn,window]
  apply Complex.ext <;> simp [frame,det_neg_left,det_neg_right,neg_div]

def miniLabels (C : IndexedSpokes) (l : ℤ) :=
  (C.window l 0 :: fixedLabels (C.window l) 0 C.s) ++ [C.window l (C.s-1)-C.window l 0]

theorem sum_subset_mini (C : IndexedSpokes) (l : ℤ) :
    ∀ u ∈ sumLabels (C.window l) 0 C.s, u ∈ C.miniLabels l := by
  intro u hu
  have h : C.window l C.s = -C.window l 0 := by simpa using C.window_negative l 0
  rcases List.mem_append.mp hu with hh|hh
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ hh)
  rw [List.mem_singleton,h,←sub_eq_add_neg] at hh
  exact List.mem_append_right _ (List.mem_singleton.mpr hh)

namespace MiniContext

variable (H : C.MiniContext)
include H

theorem mini_positive (l : ℤ) (hz : code z ∈ C.D) (hp : 0 < det (C.p l) z) :
    ∃ u ∈ C.miniLabels l, det (frame (C.p l) (C.p (l+1)) z) u = 0 := by
  have hi : 0 < C.s := by have := H.low;omega
  have hu : 0 < det z (C.p (l+C.s)) := by rw [C.turn,det_neg_right,det_swap,neg_neg];exact hp
  obtain ⟨u,hu,he⟩ := H.arc_label hz hi (by simpa using hp) hu
  exact ⟨u,C.sum_subset_mini _ _ hu,he⟩

theorem mini_detector (l : ℤ) (hz : code z ∈ C.D) :
    ∃ u ∈ C.miniLabels l, det (frame (C.p l) (C.p (l+1)) z) u = 0 := by
  rcases lt_trichotomy 0 (det (C.p l) z) with hp|hp|hp
  · exact H.mini_positive l hz hp
  · refine ⟨_,List.mem_append_left _ List.mem_cons_self,?_⟩
    rw [window,Nat.cast_zero,add_zero,frame_det (C.adj_pos _).ne',det_swap,hp.symm,neg_zero,zero_div]
  obtain ⟨u,hu,he⟩ := H.mini_positive l (show code (-z) ∈ C.D by rwa [code_neg])
    (by rwa [det_neg_right,neg_pos])
  rw [show -z = (-1:ℝ) • z by simp,frame_smul,det_smul_left,neg_one_mul,neg_eq_zero] at he
  exact ⟨u,hu,he⟩

theorem mini_close (l : ℤ) (i j : ℕ) (hi : i < j) (hj : j < C.s) :
    ∃ u ∈ C.miniLabels l, det (C.window l i - C.window l j) u = 0 := by
  rw [window,window,←frame_sub]
  exact H.mini_detector l (H.pair_labels l hi hj).2

theorem mini (l : ℤ) : C.SingleMini l (C.window l) where
  first := C.window_first _
  second := C.window_second _
  rec_iff := C.window_rec _
  order := window_order _
  height := window_height _
  no_four i _ := H.window_no_four _ i
  sums := H.window_sums _
  diffs := H.window_diffs _
  extend := H.window_extend _
  low := H.low
  high := H.high
  close := H.mini_close _
  cyclic := H.no_four
  negative := C.window_negative _
  no_four_all := H.window_no_four _
  nonrow := H.nonrow _

end MiniContext

end IndexedSpokes

end Directions.Critical
