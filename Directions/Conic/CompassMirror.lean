module

public import Directions.Conic.CompassReal

/-!
# Mirrored competitors constrain the selected neighbour
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem Near.bound_height (h : Near A s t) (hz : z∈A) (he : z≠s)
    (hy : y∈A) (hf : y≠s) (hv : height s y= -height s z) :
    |height s z|≤|height s t| := by
  obtain ⟨-,d,hd,hh⟩ := h
  have hl (x : ℂ) (hx : x∈A) (hx' : x≠s) : d*height s t≤d*height s x := by
    by_cases ht : x=t
    · rw [ht]
    exact (hh _ hx hx' ht).le
  have h₁ := hl _ hz he
  have h₂ := hl _ hy hf
  rw [hv] at h₂
  rcases lt_or_gt_of_ne hd with hd|hd
  · have := le_of_mul_le_mul_left (show -d*height s z ≤ -d*height s t by linarith) (neg_pos.mpr hd)
    have := le_of_mul_le_mul_left (show -d*(-height s z) ≤ -d*height s t by linarith) (neg_pos.mpr hd)
    exact abs_le.mpr ⟨by linarith [le_abs_self (height s t)],by linarith [le_abs_self (height s t)]⟩
  have := le_of_mul_le_mul_left h₁ hd
  have := le_of_mul_le_mul_left h₂ hd
  exact abs_le.mpr ⟨by linarith [neg_le_abs (height s t)],by linarith [neg_le_abs (height s t)]⟩

theorem Near.bound_real (h : Near A s t) (hu : UnitSet A) (hs : s∈A) (ht : t∈A)
    (hz : z∈A) (he : z≠s) (hy : y∈A) (hv : y/s=conj (z/s)) :
    (z/s).re≤(t/s).re := by
  apply (compare_real (hu _ hs) (hu _ ht) (hu _ hz) h.1.symm he).mp
  have hf : y≠s := by
    intro hh
    rw [hh,div_self (unit_ne (hu _ hs)),eq_comm,map_eq_one_iff _ (starRingEnd ℂ).injective,
      div_eq_one_iff_eq (unit_ne (hu _ hs))] at hv
    contradiction
  apply h.bound_height hz he hy hf
  rw [height,hv,height]
  simp only [chart,neg_im,neg_re,conj_im,conj_re,neg_neg,neg_div]

end Turn.Shapes

end Directions
