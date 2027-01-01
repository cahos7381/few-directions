/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Assembly.AtlasClosed
public import Critical31.Mixed.MixedInitial

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-! Close the two ends of a half-turn. In the last gap the two summands
are on the last ray and the negative of the first ray. -/

open Atlas

variable (C : IndexedSpokes)

def board (l : ℤ) : List ℕ := C.startList l (C.d l)

theorem board_length (l : ℤ) : (C.board l).length = C.s := C.start_length _ _

theorem board_n (l : ℤ) {i : ℕ} (hi : i < C.s) : n (C.board l) i = C.d (l+i) := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · rw [Nat.cast_zero,add_zero]
    rfl
  exact C.start_n h hi

theorem board_sum (l : ℤ) : (C.board l).sum = C.weight :=
  Nat.add_right_cancel (C.start_sum (C.d_pos l) le_rfl)

theorem board_span (l : ℤ) : C.Span l (C.board l) true where
  two := by rw [board_length];exact C.two
  len := (C.board_length l).le
  pos i hi := by rw [C.board_length] at hi;rw [C.board_n l hi];exact C.d_pos _
  le i hi := (C.board_n l (by rwa [C.board_length] at hi)).le
  eq i hi _ := C.board_n l (by rw [C.board_length] at hi;omega)

theorem board_window (l : ℤ) (ht : C.T=1) (hn : ¬C.FourSingles) :
    MixedWindow (C.board l) (C.chartPt l) true := (C.board_span l).window ht hn

theorem board_pt_turn (l : ℤ) (a : ℕ) : C.pt (l+C.s) a = -C.pt l a := by
  rw [pt,period,turn,smul_neg,pt]

theorem board_central_label (l : ℤ) {k : ℕ} (hk : k < C.s) :
    C.chartPt l k 0 ∈ circleLabels (C.board l) (C.chartPt l) := by
  unfold circleLabels
  apply List.mem_append_left
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨k-1,List.mem_range.mpr (by rw [C.board_length];omega),?_⟩)
  rw [show k-1+1=k by omega]
  exact List.mem_cons_self

theorem board_gap_label (l : ℤ) {k a b : ℕ} (hk : k < C.s)
    (ha : a < C.d (l+k)) (hb : b < C.d (l+k+1)) :
    frame (C.p l) (C.p (l+1)) (C.pt (l+k) a + C.pt (l+k+1) b) ∈
      circleLabels (C.board l) (C.chartPt l) := by
  unfold circleLabels
  by_cases h : k+1 < C.s
  · apply List.mem_append_left
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨k,List.mem_range.mpr (by rw [C.board_length];omega),List.mem_cons_of_mem _ ?_⟩)
    rw [C.board_n l hk,C.board_n l h,Nat.cast_succ,←add_assoc]
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,
      List.mem_map.mpr ⟨b,List.mem_range.mpr hb,?_⟩⟩
    rw [chartPt,chartPt,Nat.cast_succ,←add_assoc,frame_add]
  have he : l+k+1=l+C.s := by omega
  rw [he,C.d_period] at hb
  rw [C.board_length,show C.s-1=k by omega,he,C.board_pt_turn,←sub_eq_add_neg,frame_sub]
  apply List.mem_append_right
  rw [C.board_n l hk, C.board_n l (show 0<C.s by have := C.two;omega),Nat.cast_zero,add_zero]
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,
    List.mem_map.mpr ⟨b,List.mem_range.mpr hb,?_⟩⟩
  rw [chartPt,chartPt,Nat.cast_zero,add_zero]

theorem board_positive_label (l : ℤ) {z : ℂ} (hz : code z ∈ C.D)
    (hp : 0 < det (C.p l) z) :
    ∃ u ∈ circleLabels (C.board l) (C.chartPt l),
      det (frame (C.p l) (C.p (l+1)) z) u = 0 := by
  have hl : 0 < det (C.p (l+((0:ℕ):ℤ))) z := by simpa using hp
  have hr : 0 < det z (C.p (l+C.s)) := by rw [C.turn,det_neg_right,det_swap,neg_neg];exact hp
  obtain ⟨k,_,hk,⟨_,he⟩|⟨h₁,h₂⟩⟩ := arc_split (C:=C) (l:=l)
    (show 0 < C.s by have := C.two;omega) hl hr
  · refine ⟨_,C.board_central_label l hk,?_⟩
    rw [chartPt,pt_zero,frame_det (C.adj_pos _).ne',he,zero_div]
  obtain ⟨x,hx,y,hy,t,_,h⟩ := C.gap _ _ hz h₁ h₂
  refine ⟨_,C.board_gap_label l hk (idx_lt hx) (idx_lt hy),?_⟩
  rw [frame_det (C.adj_pos _).ne',pt,pt,idx_value hx,idx_value hy,h,
    det_smul_left,det_self,mul_zero,zero_div]

theorem board_whole_label (l : ℤ) {z : ℂ} (hz : code z ∈ C.D) :
    ∃ u ∈ circleLabels (C.board l) (C.chartPt l),
      det (frame (C.p l) (C.p (l+1)) z) u = 0 := by
  rcases lt_trichotomy 0 (det (C.p l) z) with hp|hp|hp
  · exact C.board_positive_label l hz hp
  · refine ⟨_,C.board_central_label l (show 0 < C.s by have := C.two;omega),?_⟩
    rw [chartPt,pt_zero,Nat.cast_zero,add_zero,frame_det (C.adj_pos _).ne',
      det_swap,hp.symm,neg_zero,zero_div]
  have hz' : code (-z) ∈ C.D := by rwa [code_neg]
  obtain ⟨u,hu,he⟩ := C.board_positive_label l hz' (by rwa [det_neg_right,neg_pos])
  rw [show -z = (-1:ℝ) • z by simp,frame_smul,det_smul_left,neg_one_mul,neg_eq_zero] at he
  exact ⟨u,hu,he⟩

theorem board_labels (l : ℤ) (ht : C.T = 1) :
    ∀ i a j b, i < j → j < C.s → a < n (C.board l) i → b < n (C.board l) j →
      ∃ u ∈ circleLabels (C.board l) (C.chartPt l), det (C.chartPt l i a-C.chartPt l j b) u=0 := by
  intro i a j b hi hj ha hb
  have h := ((C.board_span l).pair ht hi (by rwa [C.board_length]) ha hb).2
  rw [chartPt,chartPt,←frame_sub]
  exact C.board_whole_label l h

end IndexedSpokes

end Directions.Critical
