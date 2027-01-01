/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedSums

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

theorem MixedHit.of_smul {m : List ℕ} {w : ℕ → ℕ → ℂ} {i j b : ℕ} {z : ℂ} {t : ℝ}
    (h : MixedHit m w i j b (t • z)) (ht : t ≠ 0) : MixedHit m w i j b z := by
  simpa only [MixedHit,det_smul_left,mul_eq_zero,ht,false_or] using h

theorem det_arc_before {x u v z : ℂ} {b : ℝ} (hx : 0 ≤ det x u)
    (hv : 0 < det x v) (hu : 0 < det u v) (hb : 0 < b)
    (hl : 0 < det x z) (hr : 0 < det z (u+b • v)) : 0 < det z v := by
  have he : det x (u+b • v) * det z v = det x z * det u v + det x v * det z (u+b • v) := by
    rw [det_add_right,det_add_right,det_smul_right,det_smul_right]
    unfold det
    ring
  have hp : 0 < det x (u+b • v) := by
    rw [det_add_right,det_smul_right]
    exact add_pos_of_nonneg_of_pos hx (mul_pos hb hv)
  exact pos_of_mul_pos_right (he.symm ▸ add_pos (mul_pos hl hu) (mul_pos hv hr)) hp.le

namespace IndexedSpokes.Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool}
  {i a j b : ℕ} {z : ℂ} (W : C.Span l m f)
include W

theorem interior_label (hz : code z ∈ C.D) (hl : 0 < det (C.p l) z)
    (hf : f=true ∨ 0 < det (C.pt l (n m 0-1) + C.p (l+1)) z)
    (hr : 0 < det z (C.p (l+((m.length-2:ℕ):ℤ)) +
      C.pt (l+((m.length-1:ℕ):ℤ)) (n m (m.length-1)-1))) :
    MixedHit m (C.chartPt l) 0 (m.length-1) (n m (m.length-1)-1)
      (frame (C.p l) (C.p (l+1)) z) := by
  have hm := W.two
  have hs := W.len
  have h₀ := W.pos 0 (by omega)
  have hm' := W.pos (m.length-1) (by omega)
  have hlast : n m (m.length-1)-1 < n m (m.length-1) := by omega
  apply W.hit (by omega) (by omega) hlast hz
  · simpa using hl
  · apply det_arc_before _ _ _ (C.val_pos (W.radius (by omega) hlast)) hl hr
    · rcases Nat.eq_zero_or_pos (m.length-2) with h|h
      · rw [h,Nat.cast_zero,add_zero,det_self]
      exact (C.order _ _ (by omega) (by omega)).le
    · exact C.order _ _ (by omega) (by omega)
    · exact C.order _ _ (by omega) (by omega)
  · intro k V _ he H hu hv
    rcases hf with h|h
    · rw [W.eq _ (by omega) (Or.inr h)]
      omega
    subst k
    simp only [Nat.cast_zero,add_zero] at H hu hv ⊢
    have hi := W.le 0 (by omega)
    simp only [Nat.cast_zero,add_zero] at hi
    have hn : n m 0-1 < C.d l := by omega
    have hg := C.first_strict H (C.angleRatio_mem H hz hu hv) hu (value_mem hn) h
    rwa [value_idx hn,Nat.sub_add_cancel h₀] at hg
  intro k V he H hu hv
  have h₁ : m.length-2=k := by omega
  have h₂ : l+((m.length-1:ℕ):ℤ)=l+k+1 := by omega
  rw [h₁,h₂] at hr
  have hn := W.radius (by omega) hlast
  rw [h₂] at hn
  have hg := C.last_strict H (C.angleRatio_mem H hz hu hv) hu (value_mem hn) hr
  rwa [value_idx hn] at hg

theorem interior_chart (hz : code z ∈ C.D)
    (hi : mixedInterior m (C.chartPt l) f (frame (C.p l) (C.p (l+1)) z)) :
    MixedHit m (C.chartPt l) 0 (m.length-1) (n m (m.length-1)-1)
      (frame (C.p l) (C.p (l+1)) z) := by
  have hp := C.adj_pos l
  let t := (frame (C.p l) (C.p (l+1)) z).im
  obtain ⟨hl,hr⟩ := hi
  have ht : t ≠ 0 := left_ne_zero_of_mul hr.ne'
  apply MixedHit.of_smul _ ht
  rw [←frame_smul]
  apply W.interior_label
  · rwa [code_smul _ ht]
  · have he : det (C.p l) z = t*det (C.p l) (C.p (l+1)) :=
      (div_mul_cancel₀ _ hp.ne').symm
    rw [det_smul_right,he,←mul_assoc]
    exact mul_pos (mul_self_pos.mpr ht) hp
  · rcases hl with h|h
    · exact Or.inl h
    right
    rw [chartPt,chartPt,Nat.cast_zero,Nat.cast_one,add_zero,C.pt_zero,←frame_add,
      frame_det hp.ne',←mul_div_assoc] at h
    rw [det_smul_right]
    exact (div_pos_iff_of_pos_right hp).mp h
  rw [chartPt,chartPt,C.pt_zero,←frame_add,frame_det hp.ne',←mul_div_assoc] at hr
  rw [det_smul_left]
  exact (div_pos_iff_of_pos_right hp).mp hr

theorem diffs (ht : C.T=1) (hi : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j)
    (h : mixedInterior m (C.chartPt l) f (C.chartPt l i a - C.chartPt l j b)) :
    MixedHit m (C.chartPt l) 0 (m.length-1) (n m (m.length-1)-1)
      (C.chartPt l i a - C.chartPt l j b) := by
  rw [chartPt,chartPt,←frame_sub] at h ⊢
  exact W.interior_chart (W.pair ht hi hj ha hb).2 h

end IndexedSpokes.Span

end Directions.Critical
