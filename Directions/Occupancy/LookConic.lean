module

public import Directions.Occupancy.LookShape
public import Directions.Occupancy.ViewEnergy

/-!
# Lines in the plane of records pull back to nonzero conics through the anchors
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners

variable {a b c p l : ℂ}

def quad (a b c l p : ℂ) : ℝ :=
  turn a c p * (b.re-p.re) - turn a b p * (l.re*(c.im-p.im)-l.im*(c.re-p.re))

theorem quad_coeff (a b c l : ℂ) :
    ∃ q : Coeff, ∀ p, eval p q = quad a b c l p := by
  obtain ⟨q,hq⟩ := two_lines a c b (b+Complex.I)
  obtain ⟨r,hr⟩ := two_lines a b c (c-l)
  refine ⟨q-r,fun p => ?_⟩
  rw [map_sub,hq,hr]
  simp only [quad,turn,det,sub_re,sub_im,add_re,add_im,I_re,I_im]
  ring

theorem quad_witness (hu : a.re ≠ b.re) (hd : turn a b c ≠ 0) (l : ℂ) :
    ∃ q : Coeff, q ≠ 0 ∧ eval a q = 0 ∧ ∀ p, eval p q = quad a b c l p := by
  obtain ⟨q,hq⟩ := quad_coeff a b c l
  refine ⟨q,?_,?_,hq⟩
  · have h : eval (b+b-a) q = 2*(b.re-a.re)*turn a b c := by
      rw [hq]
      simp only [quad,turn,det,sub_re,sub_im,add_re,add_im]
      ring
    intro he
    rw [he,map_zero] at h
    exact (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hu.symm)) hd) h.symm
  rw [hq]
  simp [quad,turn,det]

theorem quad_zero (ha : p.re ≠ a.re) (hb : p.re ≠ b.re) (hc : p.re ≠ c.re)
    (hne : slope p a ≠ slope p b)
    (hl : ST.Hit l (eye (slope p a) (slope p b) (slope p c))) :
    quad a b c l p = 0 := by
  change l.re*slope p c-l.im =
    (slope p a-slope p c)/(slope p a-slope p b) at hl
  rw [eq_div_iff (sub_ne_zero.mpr hne)] at hl
  rw [quad,←cycle p a c,←cycle p a b,turn_ratio ha hc,turn_ratio ha hb,diff_slope hc]
  linear_combination (a.re-p.re)*(b.re-p.re)*(c.re-p.re)*hl

end Views

end Directions
