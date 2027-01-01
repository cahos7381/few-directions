/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalWindowFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Every direction strictly inside an arc has an intermediate label. -/

namespace IndexedSpokes

open Complex
variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {i j k m : ℕ} {x y z u v : ℂ} {a b r : ℝ}

theorem fixed_label (w : ℕ → ℂ) (hi : i < k) (hm : k < m)
    (hu : u=w (k-1)+w k ∨ u=w k) : u ∈ fixedLabels w i m := by
  refine List.mem_flatMap.mpr ⟨k,List.mem_range'.mpr ⟨k-(i+1),by omega,by omega⟩,?_⟩
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hu

theorem gap_label (w : ℕ → ℂ) (hi : i ≤ k) (hm : k < m) :
    w k + w (k+1) ∈ sumLabels w i m := by
  apply List.mem_append.mpr
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hh|rfl
  · exact Or.inl (fixed_label _ (by omega) hh (Or.inl (by simp)))
  exact Or.inr (by simp)

theorem ray_label (w : ℕ → ℂ) (hi : i < k) (hm : k < m) :
    w k ∈ sumLabels w i m :=
  List.mem_append.mpr (Or.inl (fixed_label _ hi hm (Or.inr rfl)))

namespace SingleContext

variable (H : C.SingleContext)
include H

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

theorem pair_labels (l : ℤ) (hi : i < j) (hj : j < 9) :
    code (C.p (l+i) + C.p (l+j)) ∈ C.D ∧ code (C.p (l+i) - C.p (l+j)) ∈ C.D := by
  have hs := H.count
  rcases Int.even_or_odd (l+j-(l+i)) with he|he
  · have hh := C.evenDir _ _ (by omega) (by omega) he _ (C.one _) _ (C.one _)
    simpa only [H.symm,one_smul] using And.intro hh.2.1 hh.1
  have hh := C.oddDir _ _ (by omega) (by omega) he _ (C.one _) _ (C.one _)
  rw [code_sub_swap]
  simpa only [H.symm,one_smul] using And.intro hh.1 hh.2.1

theorem window_sums (l : ℤ) (i m : ℕ) (hi : i < m) (hm : m < 9) :
    ∃ v ∈ sumLabels (C.window l) i m, det (C.window l i+C.window l m) v = 0 := by
  have hs := H.count
  have ho := C.order (l+i) (l+m) (by omega) (by omega)
  rw [window,window,←frame_add]
  apply H.arc_label (H.pair_labels l hi hm).1 hi
  · rwa [det_add_right,det_self,zero_add]
  rwa [det_add_left,det_self,add_zero]

theorem window_diffs (l : ℤ) (i j m : ℕ) (hi : i < j) (hj : j ≤ m) (hm : m < 9)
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

end SingleContext

end IndexedSpokes

end Directions.Critical
