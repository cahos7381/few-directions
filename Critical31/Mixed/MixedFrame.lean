/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedInput
public import Critical31.Spokes.CentrexTriple

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

/-- Raw points, listed by increasing radial index. -/
def pt (C : IndexedSpokes) (i : ℤ) (a : ℕ) : ℂ := value (C.A i) a • C.p i

/-- Coordinates in the first primitive pair. -/
def chartPt (C : IndexedSpokes) (l : ℤ) (i a : ℕ) : ℂ :=
  frame (C.p l) (C.p (l+1)) (C.pt (l+i) a)

variable (C : IndexedSpokes) {i l : ℤ} {a : ℕ}

theorem value_zero (i : ℤ) : value (C.A i) 0 = 1 := by
  have hz : idx (C.A i) 1 = 0 := by
    by_contra! hn
    obtain ⟨x,hx,hl⟩ := (pos_idx _ _).mp (Nat.pos_of_ne_zero hn)
    exact hl.not_ge (C.least i _ hx)
  rw [←hz,idx_value (C.one i)]

theorem value_last (i : ℤ) : value (C.A i) (C.d i-1) = C.M i := by
  have hz : revIdx (C.A i) (C.M i) = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp h
    exact (mem_filter.mp hx).2.not_ge (C.le_M (mem_filter.mp hx).1)
  have hh := idx_add (C.M_mem i)
  have he : C.d i - 1 = idx (C.A i) (C.M i) := by unfold d;omega
  rw [he,idx_value (C.M_mem i)]

theorem pt_zero (i : ℤ) : C.pt i 0 = C.p i := by
  rw [pt,C.value_zero,one_smul]

theorem chartPt_zero (l : ℤ) (i : ℕ) : C.chartPt l i 0 = C.window l i := by
  rw [chartPt,C.pt_zero,window]

theorem chartPt_re (l : ℤ) (a : ℕ) : (C.chartPt l 0 a).re = value (C.A l) a := by
  rw [chartPt,Nat.cast_zero,add_zero,pt,frame_smul,frame_first (C.adj_pos _).ne',
    Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]

theorem chartPt_im (l : ℤ) (a : ℕ) : (C.chartPt l 0 a).im = 0 := by
  rw [chartPt,Nat.cast_zero,add_zero,pt,frame_smul,frame_first (C.adj_pos _).ne',
    Complex.smul_im,smul_eq_mul,Complex.one_im,mul_zero]

theorem val_pos (h : a < C.d i) : 0 < value (C.A i) a := C.pos (value_mem h)

theorem chartPt_height (l : ℤ) (j a : ℕ) : (C.chartPt l j a).im =
    value (C.A (l+j)) a * (det (C.p l) (C.p (l+j)) / det (C.p l) (C.p (l+1))) := by
  rw [chartPt,pt,frame_smul,Complex.smul_im,smul_eq_mul]
  rfl

theorem shift_frame (l : ℤ) (k : ℕ) (z : ℂ) :
    frame (C.chartPt l k 0) (C.chartPt l (k+1) 0) (frame (C.p l) (C.p (l+1)) z) =
    frame (C.p (l+k)) (C.p (l+k+1)) z := by
  have hh : det (C.p l) (C.p (l+1)) ≠ 0 := (C.adj_pos _).ne'
  rw [chartPt_zero,chartPt_zero,window,window,Nat.cast_succ,←add_assoc]
  apply Complex.ext
  · change det _ _ / det _ _ = det _ _ / det _ _
    rw [frame_det hh,frame_det hh,div_div_div_cancel_right₀ hh]
  · change det _ _ / det _ _ = det _ _ / det _ _
    rw [frame_det hh,frame_det hh,div_div_div_cancel_right₀ hh]

theorem shift_chart (l : ℤ) (k : ℕ) : mixedShift (C.chartPt l) k = C.chartPt (l+k) := by
  funext i a
  rw [mixedShift,show C.chartPt l (k+i) a =
    frame (C.p l) (C.p (l+1)) (C.pt (l+(k+i:ℕ)) a) from rfl,C.shift_frame,
    Nat.cast_add,←add_assoc,chartPt]

/-- A list of retained sizes of consecutive spokes from l. -/
structure Span (C : IndexedSpokes) (l : ℤ) (m : List ℕ) (full : Bool) : Prop where
  two : 2 ≤ m.length
  len : m.length ≤ C.s
  pos : ∀ i, i < m.length → 0 < n m i
  le : ∀ i, i < m.length → n m i ≤ C.d (l+i)
  eq : ∀ i, i+1 < m.length → (0 < i ∨ full=true) → n m i = C.d (l+i)

namespace Span

variable {C : IndexedSpokes} {l : ℤ} {m : List ℕ} {f : Bool} (W : C.Span l m f)
include W

theorem shorten {r : List ℕ} (h : MixedPrefix r m) : C.Span l r false where
  two := h.two
  len := h.length.trans W.len
  pos := h.pos
  le := fun i hi => (h.le i hi).trans (W.le _ (hi.trans_le h.length))
  eq := by
    intro i hi hs
    have h₀ : 0 < i := hs.resolve_right (by decide)
    rw [h.same _ h₀ hi,W.eq _ (hi.trans_le h.length) (Or.inl h₀)]

theorem radius {i a : ℕ} (hi : i < m.length) (ha : a < n m i) : a < C.d (l+i) :=
  ha.trans_le (W.le i hi)

theorem order {i j : ℕ} (hi : i < j) (hj : j < m.length) : 0 < det (C.p (l+i)) (C.p (l+j)) :=
  C.order _ _ (by omega) (by have := W.len;omega)

theorem chart_order {i a j b : ℕ} (hi : i < j) (hj : j < m.length)
    (ha : a < n m i) (hb : b < n m j) : 0 < det (C.chartPt l i a) (C.chartPt l j b) := by
  rw [chartPt, chartPt, frame_det (C.adj_pos _).ne',pt,pt,det_smul_left,det_smul_right]
  exact div_pos (mul_pos (C.val_pos (W.radius (hi.trans hj) ha))
    (mul_pos (C.val_pos (W.radius hj hb)) (W.order hi hj))) (C.adj_pos _)

theorem base_height {j : ℕ} (hi : 0 < j) (hj : j < m.length) :
    0 < det (C.p l) (C.p (l+j)) / det (C.p l) (C.p (l+1)) :=
  div_pos (C.order _ _ (by omega) (by have := W.len;omega)) (C.adj_pos _)

end Span

end IndexedSpokes

end Directions.Critical
