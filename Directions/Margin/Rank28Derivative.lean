module

public import Directions.Margin.Rank28Curve

/-!
# The rank primitive has unit velocity and the prescribed cut product
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

open Complex

variable {t a b : ℝ}

theorem derivative (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt primitive (vector t) t := by
  have hv : HasDerivAt abscissa 2 t := by
    unfold abscissa
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have hr : HasDerivAt (fun x => abscissa x ^ 3/3 - abscissa x/2)
      (2*abscissa t^2-1) t := by
    convert ((hv.pow 3).div_const 3).sub (hv.div_const 2) using 1
    norm_num
    ring
  have ht' : 0 < 1-abscissa t^2 := by
    unfold abscissa
    nlinarith [ht.1,ht.2]
  have hh : HasDerivAt height ((-(2*abscissa t*2))/(2*height t)) t := by
    convert ((hv.pow 2).const_sub 1).sqrt ht'.ne' using 1
    · rfl
    norm_num [height]
  have hi : HasDerivAt (fun x => height x ^ 3/3) (-2*abscissa t*height t) t := by
    have hn : height t ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
    convert (hh.pow 3).div_const 3 using 1
    norm_num
    field_simp
  rw [vector_eq ⟨ht.1.le,ht.2.le⟩]
  exact (as_complex hr).add ((as_complex hi).mul_const I)

theorem integrate (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in Ioc a b, vector t) = primitive b - primitive a := by
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab primitive_cont.continuousOn
    (fun _ hx => derivative ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩)
    (vector_cont.intervalIntegrable _ _)

theorem primitive_zero : primitive 0 = 1/6 := by
  norm_num [primitive,height,abscissa]

theorem primitive_one : primitive 1 = -(1/6) := by
  norm_num [primitive,height,abscissa]

theorem cut_product (ht : t ∈ Icc (0:ℝ) 1) :
    ((primitive t-primitive 0)*conj (primitive 1-primitive t)).re = -(t*(1-t))/3 := by
  rw [primitive_zero,primitive_one]
  have h : (primitive t).re^2+(primitive t).im^2=1/36+t*(1-t)/3 := by
    simp only [primitive,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
    rw [div_pow (height t ^ 3),← pow_mul,show 3*2=2*3 by decide,pow_mul,height_sq ht]
    unfold abscissa
    ring
  norm_num [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linear_combination -h

end Directions.Rank28
