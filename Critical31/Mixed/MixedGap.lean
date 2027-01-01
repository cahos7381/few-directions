/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Mixed.MixedFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Saturated

variable {A B V : Finset ℝ} {l r : ℕ} {y : ℝ} (H : Saturated A B V)
include H

/-- A central interval of quotient ranks is obtained using only the first
l numerator points and the first r denominator points. -/
theorem clipped (hy : y ∈ V) (hl : 0 < l) (hr : 0 < r) (hl' : l ≤ A.card) (hr' : r ≤ B.card)
    (h₁ : A.card ≤ revIdx V y + l) (h₂ : B.card ≤ idx V y + r) :
    ∃ c d : ℕ, c < l ∧ d < r ∧ y = value A c / value B d := by
  let c := idx V y+1-B.card
  let d := B.card-1-idx V y
  have ht := H.full
  have hs := idx_add hy
  have hc : c < l := by unfold c;omega
  have hd : d < r := by unfold d;omega
  have hv := H.rank' (hc.trans_le hl') (hd.trans_le hr')
  refine ⟨c,d,hc,hd,idx_inj hy (H.hit _ (value_mem (hc.trans_le hl'))
    _ (value_mem (hd.trans_le hr'))) ?_⟩
  unfold c d at *
  omega

/-- The antidiagonal identity in the usual increasing radial indices. -/
theorem same_offset {a b : ℕ} (ha : a+1 < A.card) (hb : b+1 < B.card) :
    value A (a+1) / value B (b+1) = value A a / value B b := by
  have ha' : a < A.card := by omega
  have hb' : b < B.card := by omega
  apply idx_inj (H.hit _ (value_mem ha) _ (value_mem hb)) (H.hit _ (value_mem ha') _ (value_mem hb'))
  have := H.rank' ha hb
  have := H.rank' ha' hb'
  omega

end Saturated

namespace IndexedSpokes

def angleRatio (C : IndexedSpokes) (i : ℤ) (z : ℂ) :=
  det z (C.p (i+1)) / det (C.p i) z

variable (C : IndexedSpokes) {V : Finset ℝ} {i : ℤ} {z : ℂ} {a b : ℝ}

theorem angleRatio_mem (H : Saturated (C.A i) (C.A (i+1)) V)
    (hz : code z ∈ C.D) (hl : 0 < det (C.p i) z) (hr : 0 < det z (C.p (i+1))) :
    C.angleRatio i z ∈ V := by
  obtain ⟨x,hx,y,hy,r,hr',rfl⟩ := C.gap i z hz hl hr
  rw [angleRatio,det_smul_left,det_smul_right,mul_div_mul_left _ _ hr'.ne',
    det_add_left,det_smul_left,det_smul_left,det_self,mul_zero,add_zero,
    det_add_right,det_smul_right,det_smul_right,det_self,mul_zero,zero_add,
    mul_div_mul_right _ _ (C.adj_pos i).ne']
  exact H.hit _ hx _ hy

theorem angleRatio_det (hl : 0 < det (C.p i) z) (hb : 0 < b)
    (he : C.angleRatio i z = a / b) : det z (a • C.p i + b • C.p (i+1)) = 0 := by
  rw [angleRatio,div_eq_div_iff hl.ne' hb.ne'] at he
  rw [det_add_right,det_smul_right,det_smul_right,det_swap (C.p i) z]
  linarith

theorem sum_diff (ht : C.T = 1) {i j : ℤ} (hi : i < j) (hj : j < i+C.s)
    (ha : a ∈ C.A i) (hb : b ∈ C.A j) :
    code (a • C.p i + b • C.p j) ∈ C.D ∧ code (a • C.p i - b • C.p j) ∈ C.D := by
  rcases Int.even_or_odd (j-i) with h|h
  · have ⟨hd,hs,_⟩ := C.evenDir i j hi hj h _ ha _ hb
    exact ⟨by rwa [ht,one_smul] at hs,hd⟩
  have ⟨hs,hd,_⟩ := C.oddDir i j hi hj h _ ha _ hb
  rw [ht,one_smul,code_sub_swap] at hd
  exact ⟨hs,hd⟩

theorem det_points_eq (i : ℤ) {a b c d : ℕ}
    (hb : b < C.d (i+1)) (hd : d < C.d (i+1))
    (h : value (C.A i) a / value (C.A (i+1)) b =
      value (C.A i) c / value (C.A (i+1)) d) :
    det (C.pt i a + C.pt (i+1) b) (C.pt i c + C.pt (i+1) d) = 0 := by
  rw [div_eq_div_iff (C.val_pos hb).ne' (C.val_pos hd).ne'] at h
  simp only [pt,det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
    det_swap (C.p i) (C.p (i+1))]
  linear_combination det (C.p i) (C.p (i+1))*h

end IndexedSpokes

end Directions.Critical
