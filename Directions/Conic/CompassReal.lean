module

public import Directions.Conic.CompassHeight

/-!
# Nearest labels and the pole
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


theorem compare_real (hs : ‖s‖=1) (ht : ‖t‖=1) (hz : ‖z‖=1)
    (hts : t≠s) (hzs : z≠s) :
    |height s z|≤|height s t| ↔ (z/s).re≤(t/s).re := by
  have h₁ := height_sq hs ht hts
  have h₂ := height_sq hs hz hzs
  rw [←sq_le_sq]
  constructor
  · intro h
    by_contra! he
    have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left he (1:ℝ))
      (show 0<height s z^2+1 by positivity)
    have hv := mul_le_mul_of_nonneg_right (add_le_add_left h 1) (diff_pos hs ht hts).le
    nlinarith
  intro h
  by_contra! he
  have hh := mul_lt_mul_of_pos_right (add_lt_add_left he 1) (diff_pos hs hz hzs)
  have hv := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (show 0≤height s t^2+1 by positivity)
  nlinarith

theorem near_of_max (hA : UnitSet A) (hs : s∈A) (ht : t∈A) (hne : s≠t)
    (h : ∀ z∈A, z≠s → (z/s).re≤(t/s).re) : Near A s t := by
  have h₁ (z : ℂ) (hz : z∈A) (he : z≠s) (hd : z≠t) :
      |height s z|≤|height s t| ∧ height s z≠height s t := by
    refine ⟨(compare_real (hA _ hs) (hA _ ht) (hA _ hz) hne.symm he).mpr (h _ hz he),?_⟩
    intro hh
    apply hd
    have hv := congrArg wrap hh
    rwa [height_code (hA _ hs) (hA _ hz) he,height_code (hA _ hs) (hA _ ht) hne.symm,
      neg_inj,div_left_inj₀ (unit_ne (hA _ hs))] at hv
  refine ⟨hne,?_⟩
  rcases le_total (height s t) 0 with hl|hl
  · refine ⟨1,one_ne_zero,?_⟩
    intro z hz he hd
    obtain ⟨hh,hv⟩ := h₁ _ hz he hd
    rw [one_mul,one_mul]
    rw [abs_of_nonpos hl] at hh
    exact lt_of_le_of_ne (by linarith [(abs_le.mp hh).1]) hv.symm
  refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
  intro z hz he hd
  obtain ⟨hh,hv⟩ := h₁ _ hz he hd
  rw [neg_one_mul,neg_one_mul,neg_lt_neg_iff]
  rw [abs_of_nonneg hl] at hh
  exact lt_of_le_of_ne (abs_le.mp hh).2 hv

end Turn.Shapes

end Directions
