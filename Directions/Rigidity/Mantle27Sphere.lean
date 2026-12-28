module

public import Directions.Rigidity.Mantle27SlopeCharge

/-!
# A finite Gram factorization of the spherical chord kernel
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


/-- Twice-repeated coordinates avoid square roots in the Gram factorization. -/
def feature (j : Fin 6) (x : ℂ) : ℝ :=
  ![1,‖x‖^2,x.re,x.re,x.im,x.im] j / (1+‖x‖^2)

def chord (x y : ℂ) : ℝ :=
  1-‖x-y‖^2/((1+‖x‖^2)*(1+‖y‖^2))

theorem continuous_feature (j : Fin 6) : Continuous (feature j) := by
  unfold feature
  fin_cases j <;> simp <;> fun_prop (disch := intros; positivity)

theorem continuous_chord : Continuous (Function.uncurry chord) := by
  unfold Function.uncurry chord
  fun_prop (disch := intros; positivity)

theorem chord_gram (x y : ℂ) :
    chord x y = ∑ j, feature j x * feature j y := by
  simp [chord,feature,Fin.sum_univ_succ]
  field_simp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem chord_nonneg (x y : ℂ) : 0 ≤ chord x y := by
  unfold chord
  rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  have he : (1+‖x‖^2)*(1+‖y‖^2) - ‖x-y‖^2 =
      (1+x.re*y.re+x.im*y.im)^2+(x.re*y.im-x.im*y.re)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  exact sub_nonneg.mp (he.trans_ge (by positivity))

theorem chord_le (x y : ℂ) : chord x y ≤ 1 :=
  sub_le_self _ (by positivity)

theorem chord_lt {x y : ℂ} (h : x ≠ y) : chord x y < 1 :=
  sub_lt_self _ (div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))) (by positivity))

theorem feature_bound (j : Fin 6) (x : ℂ) : ‖feature j x‖ ≤ 1 := by
  have h : feature j x * feature j x ≤ ∑ i, feature i x * feature i x :=
    Finset.single_le_sum (f := fun i => feature i x * feature i x)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [← chord_gram] at h
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith only [h,chord_le x x]

end Directions.Mantle
