module

public import Directions.Mantle27LiteralStatement
public import Directions.Occupancy.Coordinates

/-!
# Undirected slopes, projective lines, triangle areas and the exact threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Literal


variable {P : Finset ℂ} {p q r s u v : ℂ} {m n k : ℕ}

theorem mem_slopes {d : Option ℝ} :
    d ∈ slopes P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ slope p q = d := by
  simp only [slopes,mem_image,mem_offDiag,Prod.exists,and_assoc]
  grind

theorem slope_eq_iff (hpq : p ≠ q) (hrs : r ≠ s) :
    slope p q = slope r s ↔ det (p-q) (r-s) = 0 := by
  simp only [slope,det,sub_re,sub_im]
  by_cases h : q.re = p.re
  · have hi : p.im ≠ q.im := fun he => hpq (Complex.ext h.symm he)
    by_cases h' : s.re = r.re
    · simp [h,h']
    simp [h,h',sub_eq_zero,hi,Ne.symm h']
  by_cases h' : s.re = r.re
  · have hi : r.im ≠ s.im := fun he => hrs (Complex.ext h'.symm he)
    simp [h,h',sub_eq_zero,hi,Ne.symm h]
  rw [ite_eq_right h,ite_eq_right h',Option.some.injEq,
    div_eq_div_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr h')]
  constructor <;> intro he <;> linarith only [he]

theorem slope_eq_ray (hpq : p ≠ q) (hrs : r ≠ s) :
    slope p q = slope r s ↔ ray (p-q) = ray (r-s) := by
  have hp := sub_ne_zero.mpr hpq
  have hr := sub_ne_zero.mpr hrs
  rw [slope_eq_iff hpq hrs,ray_eq_iff hp hr,code_eq_iff_det hp hr]

theorem slope_swap (p q : ℂ) : slope p q = slope q p := by
  by_cases h : p = q
  · rw [h]
  rw [slope_eq_ray h (Ne.symm h),ray_eq_iff (sub_ne_zero.mpr h) (sub_ne_zero.mpr (Ne.symm h)),
    code_sub_swap]

theorem card_slopes (P : Finset ℂ) : (slopes P).card = (lines P).card := by
  apply card_image_eq_of_fibers
  exact fun _ hi _ hj => slope_eq_ray (mem_offDiag.mp hi).2.2 (mem_offDiag.mp hj).2.2

theorem no_three_iff : NoThreeCollinear P ↔ General P := by
  constructor
  · intro h p hp q hq r hr hpq hpr hqr hc
    have he := (collinear_iff_turn hpq hpr).mp hc
    exact h p hp q hq r hr hpq hpr hqr (sub_eq_zero.mp he)
  intro h p hp q hq r hr hpq hpr hqr he
  exact h.turn_ne hp hq hr hpq hpr hqr (sub_eq_zero.mpr he)

theorem threshold_lt :
    (m : ℝ) < 3 * ((n : ℝ) - 1) / 2 ↔ 2*m + 3 < 3*n := by
  have he : (m : ℝ) < 3 * ((n : ℝ) - 1) / 2 ↔ 2*(m : ℝ) + 3 < 3*(n : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [he]
  norm_cast

theorem threshold_eq :
    (m : ℝ) = 3 * ((n : ℝ) - 1) / 2 ↔ 2*m + 3 = 3*n := by
  have he : (m : ℝ) = 3 * ((n : ℝ) - 1) / 2 ↔ 2*(m : ℝ) + 3 = 3*(n : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [he]
  norm_cast

end Directions.Literal
