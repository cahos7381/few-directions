/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.AtlasBoard
public import Critical31.Extreme.ExtremeRayEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-! The missing comparisons across the closing gap. -/

open Atlas

variable (C : IndexedSpokes)

theorem board_wrap (l : ℤ) (a b : ℕ)
    (ha : a+1 < n (C.board l) ((C.board l).length-1))
    (hb : b+1 < n (C.board l) 0) :
    det (C.chartPt l ((C.board l).length-1) (a+1) - C.chartPt l 0 (b+1))
      (C.chartPt l ((C.board l).length-1) a - C.chartPt l 0 b) = 0 := by
  have hs := C.two
  rw [C.board_length,C.board_n l (by omega)] at ha
  rw [C.board_n l (by omega),Nat.cast_zero,add_zero] at hb
  let j := l+((C.s-1:ℕ):ℤ)
  have he : j+1 = l+C.s := by unfold j;omega
  have hb' : b+1 < C.d (j+1) := by rwa [he,d_period]
  obtain ⟨V,H⟩ := C.sat j
  have hh := C.det_points_eq j hb' (show b < C.d (j+1) by omega) (H.same_offset ha hb')
  rw [he,C.board_pt_turn,C.board_pt_turn,←sub_eq_add_neg,←sub_eq_add_neg] at hh
  rw [C.board_length,chartPt,chartPt,chartPt,chartPt,Nat.cast_zero,add_zero,←frame_sub,
    ←frame_sub,frame_det (C.adj_pos _).ne',hh,zero_div]

theorem board_level {l : ℤ}
    (h : ∀ i a, 0 < i → i < (C.board l).length → a < n (C.board l) i →
      (C.chartPt l i a).im=1) : C.ParallelRow l := by
  intro j hj hj' a ha
  let k := (j-l).toNat
  have hk : 0 < k := by unfold k;omega
  have hk' : k < C.s := by unfold k;omega
  have he : l+k=j := by unfold k;omega
  have H := h k (idx (C.A j) a) hk (by rwa [board_length]) (by
    rw [C.board_n l hk',he];exact idx_lt ha)
  rw [chartPt,pt,he,idx_value ha] at H
  change det (C.p l) (a • C.p j) / det (C.p l) (C.p (l+1)) = 1 at H
  exact (div_eq_one_iff_eq (C.adj_pos _).ne').mp H

theorem board_complete (l : ℤ) (ht : C.T=1) (hn : ¬C.FourSingles)
    (hw : C.weight ≤ 24) (hs : 3 ≤ C.s) (ho : ¬C.ParallelRow l) :
    Complete (C.board l) (C.chartPt l) where
  full := C.board_window l ht hn
  bound := by rwa [C.board_sum]
  many := by rwa [C.board_length]
  diff i a j b hi hj := C.board_labels l ht i a j b hi (by rwa [C.board_length] at hj)
  off h := ho (C.board_level h)
  wrap := C.board_wrap l

theorem exterior_min (l : ℤ) (hs : 3 ≤ C.s) : C.d l + 2 ≤ C.weight := by
  have h : ∑ _ ∈ range (C.s-1), (1:ℕ) ≤ ∑ i ∈ range (C.s-1), C.d (l+1+i) :=
    sum_le_sum (fun i _ => C.d_pos _)
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at h
  rw [C.initial_weight l]
  omega

theorem board_short (S : MixedSymbolic) (G : MixedGraph) {l : ℤ}
    (ht : C.T=1) (hn : ¬C.FourSingles) (hs : 3 ≤ C.s)
    (hu : C.d (l+1) = 1) (ho : ¬C.ParallelRow l) : C.d l ≤ 5 := by
  by_contra! hd
  apply ho
  by_cases h : C.weight ≤ C.d l + 2
  · exact C.two_exterior_short hs ht (by have := C.exterior_min l hs;omega) h
  have W := C.start_span (l:=l) (t:=6) (by decide) hd
  have hq := S.long (W.window ht hn) rfl (W.single_next hu)
    (by rwa [C.start_length]) (by have := C.start_sum (l:=l) (t:=6) (by decide) hd;omega)
  exact C.long_row G ht hn (by omega) hu hq (by omega)

end IndexedSpokes

end Directions.Critical
