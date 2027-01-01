/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedRanks

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool}
  {i a j b : ℕ} {z : ℂ}

theorem arc_split (hi : i < j) (hl : 0 < det (C.p (l+i)) z)
    (hr : 0 < det z (C.p (l+j))) :
    ∃ k : ℕ, i ≤ k ∧ k < j ∧ ((i < k ∧ det z (C.p (l+k)) = 0) ∨
      (0 < det (C.p (l+k)) z ∧ 0 < det z (C.p (l+k+1)))) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hn : det z (C.p (l+i)) < 0 := by rwa [det_swap,neg_lt_zero]
    rcases lt_trichotomy 0 (det z (C.p (l+j))) with h|h|h
    · have h' : i < j := by
        by_contra! hh
        rw [show i=j by omega] at hn
        linarith
      obtain ⟨k,hk,hj,he⟩ := ih h' h
      exact ⟨k,hk,by omega,he⟩
    · have h' : i < j := by
        by_contra! hh
        rw [show i=j by omega] at hn
        linarith
      exact ⟨j,h'.le,by omega,Or.inl ⟨h',h.symm⟩⟩
    rw [Nat.cast_succ,←add_assoc] at hr
    exact ⟨j,by omega,by omega,Or.inr ⟨by rw [det_swap];linarith,hr⟩⟩

namespace Span

variable (W : C.Span l m f)
include W

theorem hit (hi : i < j) (hj : j < m.length) (hb : b < n m j)
    (hz : code z ∈ C.D) (hl : 0 < det (C.p (l+i)) z) (hr : 0 < det z (C.p (l+j)))
    (left : ∀ (k : ℕ) (V : Finset ℝ), i ≤ k → k=0 →
      Saturated (C.A (l+k)) (C.A (l+k+1)) V →
      0 < det (C.p (l+k)) z → 0 < det z (C.p (l+k+1)) →
      C.d (l+k) ≤ revIdx V (C.angleRatio (l+k) z) + n m k)
    (right : ∀ (k : ℕ) (V : Finset ℝ), k+1=j →
      Saturated (C.A (l+k)) (C.A (l+k+1)) V →
      0 < det (C.p (l+k)) z → 0 < det z (C.p (l+k+1)) →
      C.d (l+k+1) ≤ idx V (C.angleRatio (l+k) z) + (b+1)) :
    MixedHit m (C.chartPt l) i j b (frame (C.p l) (C.p (l+1)) z) := by
  obtain ⟨k,hki,hkj,he⟩ := arc_split hi hl hr
  refine ⟨k,hki,hkj,?_⟩
  rcases he with ⟨hk,hk'⟩|⟨hu,hv⟩
  · exact Or.inl ⟨hk,by rw [chartPt,pt_zero,frame_det (C.adj_pos _).ne',hk',zero_div]⟩
  obtain ⟨V,H⟩ := C.sat (l+k)
  have hf := C.angleRatio_mem H hz hu hv
  have ha : C.d (l+k) ≤ revIdx V (C.angleRatio (l+k) z) + n m k := by
    rcases Nat.eq_zero_or_pos k with h|h
    · exact left k V hki h H hu hv
    rw [W.eq _ (by omega) (Or.inl h)]
    omega
  let r := if k+1=j then b+1 else n m (k+1)
  have hR : 0 < r ∧ r ≤ n m (k+1) ∧
      C.d (l+k+1) ≤ idx V (C.angleRatio (l+k) z) + r := by
    unfold r
    split
    next h =>
      rw [h]
      exact ⟨by omega,by omega,right k V h H hu hv⟩
    next h =>
      refine ⟨W.pos _ (by omega),le_rfl,?_⟩
      rw [W.eq _ (by omega) (Or.inl (by omega)),Nat.cast_succ,←add_assoc]
      omega
  have hR' := hR.2.1.trans (W.le (k+1) (by omega))
  rw [Nat.cast_succ,←add_assoc] at hR'
  obtain ⟨c,d,hc,hd,he⟩ := H.clipped hf (W.pos k (by omega)) hR.1
    (W.le k (by omega)) hR' ha hR.2.2
  refine Or.inr ⟨c,d,hc,hd.trans_le hR.2.1,?_,?_⟩
  · intro heq
    rw [show r=b+1 by unfold r;rw [ite_eq_left heq]] at hd
    omega
  rw [chartPt,chartPt,Nat.cast_succ,←add_assoc,←frame_add,frame_det (C.adj_pos _).ne',
    pt,pt,C.angleRatio_det hu (C.val_pos (hd.trans_le hR')) he,zero_div]

end Span

end IndexedSpokes

end Directions.Critical
