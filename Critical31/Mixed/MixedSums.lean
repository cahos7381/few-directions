/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedInside

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool}
  {i a j b : ℕ} {z : ℂ} (W : C.Span l m f)
include W

theorem pair (ht : C.T=1) (hi : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) :
    code (C.pt (l+i) a + C.pt (l+j) b) ∈ C.D ∧
    code (C.pt (l+i) a - C.pt (l+j) b) ∈ C.D := by
  exact C.sum_diff ht (by omega) (by have := W.len;omega)
    (value_mem (W.radius (hi.trans hj) ha)) (value_mem (W.radius hj hb))

theorem sums (ht : C.T=1) (hi : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) :
    MixedHit m (C.chartPt l) i j b (C.chartPt l i a + C.chartPt l j b) := by
  rw [chartPt,chartPt,←frame_add]
  have hu := W.radius (hi.trans hj) ha
  have hv := W.radius hj hb
  apply W.hit hi hj hb (W.pair ht hi hj ha hb).1
  · rw [pt,pt,det_add_right,det_smul_right,det_smul_right,det_self,mul_zero,zero_add]
    exact mul_pos (C.val_pos hv) (W.order hi hj)
  · rw [pt,pt,det_add_left,det_smul_left,det_smul_left,det_self,mul_zero,add_zero]
    exact mul_pos (C.val_pos hu) (W.order hi hj)
  · intro k V hk he H hl hr
    rw [show k=i by omega] at H hl hr ⊢
    have hh := C.first_rank_limit H (a:=value (C.A (l+i)) a) (z:=C.pt (l+j) b)
      (fun x hx => (C.sum_diff ht (by omega) (by have := W.len;omega) hx (value_mem hv)).1) hl hr
    have he := idx_add (value_mem hu)
    rw [value_idx hu] at he
    unfold pt at *
    unfold d
    omega
  intro k V hk H hl hr
  have he : l+j=l+k+1 := by omega
  rw [he] at hl hr hv ⊢
  have hh := C.last_rank_limit H (b:=value (C.A (l+k+1)) b) (z:=C.pt (l+i) a)
    (fun x hx => (C.sum_diff ht (by omega) (by have := W.len;omega) (value_mem hu) hx).1) hl hr
  have hf := idx_add (value_mem hv)
  rw [value_idx hv] at hf
  unfold pt at *
  unfold d
  omega

theorem offset (hi : i+1 < m.length) (ha : a+1 < n m i) (hb : b+1 < n m (i+1)) :
    det (C.chartPt l i (a+1) + C.chartPt l (i+1) (b+1))
      (C.chartPt l i a + C.chartPt l (i+1) b) = 0 := by
  have hu := W.radius (show i<m.length by omega) ha
  have hv := W.radius hi hb
  rw [Nat.cast_succ,←add_assoc] at hv
  obtain ⟨V,H⟩ := C.sat (l+i)
  have he := C.det_points_eq _ hv (show b < C.d (l+i+1) by omega) (H.same_offset hu hv)
  rw [chartPt,chartPt,chartPt,chartPt,Nat.cast_succ,←add_assoc,←frame_add,←frame_add,
    frame_det (C.adj_pos _).ne',he,zero_div]

theorem three (ht : C.T=1) (hi : i+2 < m.length) :
    let x := C.chartPt l i 0
    let y := C.chartPt l (i+1) (n m (i+1)-1)
    let z := C.chartPt l (i+2) 0
    det (x+z) (x+y)=0 ∨ det (x+z) y=0 ∨ det (x+z) (y+z)=0 := by
  have hs := W.len
  obtain ⟨r,a,hr,ha,he,hc⟩ := C.triple_symm (by omega) ht (l+i)
  simp only [chartPt,C.value_zero,one_smul,W.eq (i+1) (by omega) (Or.inl (by omega)),pt,C.value_last,
    Nat.cast_one,Nat.cast_add,Nat.cast_ofNat,←add_assoc,←frame_add,
    frame_det (C.adj_pos _).ne',div_eq_zero_iff,(C.adj_pos _).ne',or_false]
  rcases hc with hr'|ha'
  · right;left
    rw [he,hr']
    simp only [neg_smul,one_smul,←add_assoc,add_neg_cancel,zero_add,det_smul_left,det_self,mul_zero]
  rcases le_total 1 r with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha'
    right;right
    rw [he,ha']
    simp only [det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
      det_swap (C.p (l+i)) (C.p (l+i+1))]
    ring
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha'
  left
  rw [he,ha']
  simp only [det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
    det_swap (C.p (l+i)) (C.p (l+i+1))]
  ring

end IndexedSpokes.Span

end Directions.Critical
