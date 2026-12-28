module

public import Directions.Conic.GateLocus

/-!
# Exchanging the extremal labels reverses the orientation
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


theorem height_code (hs : ‖s‖=1) (hz : ‖z‖=1) (hne : z≠s) :
    wrap (height s z)=-(z/s) :=
  wrap_chart (by rw [norm_neg,norm_div,hz,hs,div_one])
    (by rw [Ne,neg_inj,div_eq_one_iff_eq (unit_ne hs)];exact hne)

theorem height_swap (hs : ‖s‖=1) (ht : ‖t‖=1) :
    height t s= -height s t := by
  have hh : s/t=conj (t/s) := by
    rw [map_div₀,conj_unit ht,conj_unit hs,inv_div_inv]
  rw [height,height,hh]
  simp only [chart,neg_im,neg_re,conj_im,conj_re,neg_neg,neg_div]

theorem height_changed (hs : ‖s‖=1) (ht : ‖t‖=1) (hz : ‖z‖=1)
    (hst : s≠t) (hzs : z≠s) (hzt : z≠t) :
    (height s z-height s t)*(height t z-height t s)<0 := by
  let a := height s t
  let b := height s z
  have ha : wrap a=-(t/s) := height_code hs ht hst.symm
  have hb : wrap b=-(z/s) := height_code hs hz hzs
  have h₁ : b≠a := fun h => hzt ((div_left_inj₀ (unit_ne hs)).mp (neg_inj.mp
    (hb.symm.trans ((congrArg wrap h).trans ha))))
  have h₂ : det (axis a) (axis b)=b-a := by simp [det]
  have h₃ : height t z=-(1+a*b)/(b-a) := by
    have he : z/t=code (axis b)/code (axis a) := by
      change z/t=wrap b/wrap a
      rw [ha,hb,neg_div_neg_eq];have := unit_ne hs;field_simp
    rw [height,he,chart_quot (by rw [h₂];exact sub_ne_zero.mpr h₁),h₂,axis_re,axis_re,
      axis_im,axis_im,one_mul]
  rw [height_swap hs ht,h₃]
  change (b-a)*(-(1+a*b)/(b-a)- -a)<0
  rw [mul_sub,mul_div_cancel₀ _ (sub_ne_zero.mpr h₁)]
  nlinarith [sq_nonneg a]

end Turn.Shapes

end Directions
