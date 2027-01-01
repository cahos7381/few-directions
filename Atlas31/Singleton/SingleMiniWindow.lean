/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniPair
public import Critical31.Rational.CriticalWindows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

open Complex
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z u v : ℂ} {a b r : ℝ}

namespace MiniContext

variable {size : ℕ}

theorem fixed_label_ne (ho : ∀ i j, i < j → j < size → 0 < det (w i) (w j))
    (hm : m < size) (hu : u ∈ fixedLabels w i m) : u ≠ 0 := by
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,hk⟩ := List.mem_range'.mp hk
  rw [one_mul] at hk
  have hp := ho (k-1) k (by omega) (by omega)
  have h₁ : 0 < det (w (k-1)) u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · rwa [det_add_right,det_self,zero_add]
    exact hp
  intro he
  simp [he,det] at h₁

theorem available_line (ho : ∀ i j, i < j → j < size → 0 < det (w i) (w j))
    (hi : i < m-1) (hm : m < size)
    (hs : ∃ u ∈ sumLabels w i m, det (w i+w m) u = 0) :
    ∃ u ∈ linesTo w i m, u ≠ 0 ∧ det (w i+w m) u = 0 := by
  obtain ⟨u,hu,h⟩ := hs
  rcases List.mem_append.mp hu with hu|hu
  · exact ⟨u,List.mem_append.mpr (Or.inl hu),fixed_label_ne ho hm hu,h⟩
  have he := List.mem_singleton.mp hu
  rw [he] at h
  refine ⟨w (m-1)-w i,List.mem_append.mpr (Or.inr (by simp)),?_,?_⟩
  · intro h'
    have hp := ho _ _ hi (by omega)
    rw [sub_eq_zero.mp h',det_self] at hp
    exact hp.false
  rw [show w (m-1)-w i = (w (m-1)+w m)-(w i+w m) by abel,
    det_sub_right,h,det_self,sub_zero]

variable (H : C.MiniContext)
theorem window_order (l : ℤ) (i j : ℕ) (hi : i<j) (hj : j<C.s) :
    0 < det (C.window l i) (C.window l j) := by
  rw [window,window,frame_det (C.adj_pos _).ne']
  exact div_pos (C.order _ _ (by omega) (by omega)) (C.adj_pos _)

theorem window_height (l : ℤ) (j : ℕ) (hi : 0<j) (hj : j<C.s) : 0 < (C.window l j).im := by
  exact div_pos (C.order l (l+j) (by omega) (by omega)) (C.adj_pos _)

include H

theorem window_no_four (l : ℤ) (i : ℕ) :
    ¬(Directions.turn (C.window l i) (C.window l (i+1)) (C.window l (i+2)) = 0 ∧
      Directions.turn (C.window l (i+1)) (C.window l (i+2)) (C.window l (i+3)) = 0) := by
  have hp := (C.adj_pos l).ne'
  simpa only [window,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←add_assoc,frame_turn hp,
    div_eq_zero_iff,hp,or_false] using H.no_four (l+i)

theorem raw_label (hz : code z ∈ C.D) (hi : i < m)
    (hl : 0 < det (C.p (l+i)) z) (hu : 0 < det z (C.p (l+m))) :
    ∃ k : ℕ, i ≤ k ∧ k < m ∧
      (det z (C.p (l+k) + C.p (l+((k+1:ℕ):ℤ))) = 0 ∨
       (i < k ∧ det z (C.p (l+k)) = 0)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hneg : det z (C.p (l+i)) < 0 := by rw [det_swap];linarith
    rcases lt_trichotomy 0 (det z (C.p (l+m))) with h|h|h
    · have hlt : i < m := by
        by_contra! hn
        have : i=m := by omega
        subst i;linarith
      obtain ⟨k,hk,hm,he⟩ := ih hlt h
      exact ⟨k,hk,by omega,he⟩
    · have hlt : i < m := by
        by_contra! hn
        have : i=m := by omega
        subst i;linarith
      exact ⟨m,hlt.le,by omega,Or.inr ⟨hlt,h.symm⟩⟩
    refine ⟨m,by omega,by omega,Or.inl ?_⟩
    rw [Nat.cast_add,Nat.cast_one,←add_assoc]
    rw [Nat.cast_succ,←add_assoc] at hu
    exact C.gap_single_det _ (H.single _) (H.single _) hz (by rw [det_swap];linarith) hu

theorem arc_label (hz : code z ∈ C.D) (hi : i < m)
    (hl : 0 < det (C.p (l+i)) z) (hu : 0 < det z (C.p (l+m))) :
    ∃ v ∈ sumLabels (C.window l) i m, det (frame (C.p l) (C.p (l+1)) z) v = 0 := by
  obtain ⟨k,hk,hm,h|⟨hi',h⟩⟩ := H.raw_label hz hi hl hu
  · refine ⟨_,gap_label _ hk hm,?_⟩
    rw [window,window,←frame_add,frame_det (C.adj_pos _).ne',h,zero_div]
  refine ⟨_,ray_label _ hi' hm,?_⟩
  rw [window,frame_det (C.adj_pos _).ne',h,zero_div]

theorem pair_labels (l : ℤ) (hi : i < j) (hj : j < C.s) :
    code (C.p (l+i) + C.p (l+j)) ∈ C.D ∧ code (C.p (l+i) - C.p (l+j)) ∈ C.D := by
  rcases Int.even_or_odd (l+j-(l+i)) with he|he
  · have hh := C.evenDir _ _ (by omega) (by omega) he _ (C.one _) _ (C.one _)
    simpa only [H.symm,one_smul] using And.intro hh.2.1 hh.1
  have hh := C.oddDir _ _ (by omega) (by omega) he _ (C.one _) _ (C.one _)
  rw [code_sub_swap]
  simpa only [H.symm,one_smul] using And.intro hh.1 hh.2.1

theorem window_sums (l : ℤ) (i m : ℕ) (hi : i < m) (hm : m < C.s) :
    ∃ v ∈ sumLabels (C.window l) i m, det (C.window l i+C.window l m) v = 0 := by
  have ho := C.order (l+i) (l+m) (by omega) (by omega)
  rw [window,window,←frame_add]
  apply H.arc_label (H.pair_labels l hi hm).1 hi
  · rwa [det_add_right,det_self,zero_add]
  rwa [det_add_left,det_self,add_zero]

theorem window_diffs (l : ℤ) (i j m : ℕ) (hi : i < j) (hj : j ≤ m) (hm : m < C.s)
    (hd : 0 < (C.window l i - C.window l j).im * det (C.window l i - C.window l j) (C.window l m)) :
    ∃ v ∈ sumLabels (C.window l) 0 m, det (C.window l i - C.window l j) v = 0 := by
  have hh := (H.pair_labels l hi (by omega)).2
  let z := C.p (l+i) - C.p (l+j)
  have hp := C.adj_pos l
  rw [window,window,window,←frame_sub,frame_det hp.ne'] at hd
  change 0 < det (C.p l) z / det (C.p l) (C.p (l+1)) *
    (det z (C.p (l+m)) / det (C.p l) (C.p (l+1))) at hd
  rw [div_mul_div_comm] at hd
  have h := (lt_div_iff₀ (mul_pos hp hp)).mp hd
  rw [zero_mul] at h
  rw [window,window,←frame_sub]
  rcases mul_pos_iff.mp h with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact H.arc_label hh (by omega) (by simpa only [Nat.cast_zero,add_zero] using hl) hu
  obtain ⟨v,hv,he⟩ := H.arc_label (l:=l) (m:=m) (i:=0) (z:=-z)
    (by rw [code_neg];exact hh) (by omega)
    (by rw [Nat.cast_zero,add_zero,det_neg_right];exact neg_pos.mpr hl)
    (by rw [det_neg_left];exact neg_pos.mpr hu)
  have hf : frame (C.p l) (C.p (l+1)) (-z) = -frame (C.p l) (C.p (l+1)) z := by
    apply Complex.ext <;> simp [frame,det_neg_right,det_neg_left,neg_div]
  rw [hf,det_neg_left,neg_eq_zero] at he
  exact ⟨v,hv,he⟩

theorem window_lead (l : ℤ) (m : ℕ) (aa : Bool) (hl : 4 ≤ m) (hm : m < C.s)
    (ha : aa = true → C.AllA) :
    ∃ u ∈ leadLines (C.window l) m aa, u ≠ 0 ∧
      det (C.window l (m-2)+C.window l m) u = 0 := by
  cases aa with
  | false =>
    exact available_line (window_order (C:=C) l) (by omega) hm (H.window_sums l _ _ (by omega) hm)
  | true =>
    refine ⟨C.window l (m-1),by simp [leadLines],?_,?_⟩
    · intro he
      have hu := window_height (C:=C) l (m-1) (by omega) (by omega)
      simp [he] at hu
    obtain ⟨a,_,he⟩ := ha rfl (l+((m-2:ℕ):ℤ))
    have hr := (C.window_rec l (m-2) a 1).mp he
    rw [show m-2+2=m by omega,show m-2+1=m-1 by omega,one_smul] at hr
    have h' : C.window l (m-2)+C.window l m = a • C.window l (m-1) := by
      rw [hr,add_sub_cancel]
    rw [h',det_smul_left,det_self,mul_zero]

theorem window_extend (l : ℤ) (m : ℕ) (aa : Bool) (hl : 4 ≤ m) (hm : m < C.s)
    (ha : aa = true → C.AllA)
    (ht : Directions.turn (C.window l 0) (C.window l 1) (C.window l 2) ≠ 0) :
    ∃ j : ℕ, j < 3 ∧ j ≠ m-2 ∧
    ∃ u ∈ leadLines (C.window l) m aa, ∃ v ∈ linesTo (C.window l) j m, det u v ≠ 0 ∧
      C.window l m =
        (det (C.window l (m-2) - C.window l j) v / det u v) • u - C.window l (m-2) := by
  obtain ⟨u,hu,hnu,hx⟩ := H.window_lead l m aa hl hm ha
  obtain ⟨j,hj,hnj,hne⟩ := nonparallel_source _ _ hnu hx ht
  obtain ⟨v,hv,hnv,hy⟩ := available_line (window_order (C:=C) l) (show j < m-1 by omega) hm
    (H.window_sums l j m (by omega) hm)
  have huv : det u v ≠ 0 := by
    intro hh
    exact hne (det_line_zero hnv (by rw [det_swap,hh,neg_zero]) (by rw [det_swap,hy,neg_zero]))
  exact ⟨j,hj,hnj,u,hu,v,hv,huv,line_intersection hx hy huv⟩

end MiniContext

end IndexedSpokes

end Directions.Critical
