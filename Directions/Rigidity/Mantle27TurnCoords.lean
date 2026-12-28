module

public import Directions.Rigidity.Mantle27Arc
public import Directions.Rigidity.Mantle27BoundaryRule

/-!
# Reflection of the lower half-circle and the logarithmic angular bound
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Metric Real
open scoped ComplexConjugate

abbrev rise (θ : ℝ) := |Real.sin θ|

theorem rise_pos : ∀ᵐ θ ∂turn, 0 < rise θ :=
  turn_sine.mono fun _ h => abs_pos.mpr h

theorem turn_sweep : Sweep turn Real.cos rise := by
  refine ⟨continuous_cos.measurable,continuous_sin.abs.measurable,
    ae_of_all _ abs_cos_le_one,rise_pos.mono (fun _ h => ⟨h,abs_sin_le_one _⟩),?_⟩
  have hi : Integrable rise turn :=
    (integrable_const (1:ℝ)).mono' continuous_sin.abs.aestronglyMeasurable
      (ae_of_all _ fun θ => by simpa [rise] using abs_sin_le_one θ)
  rw [integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _) hi]
  have he : Function.support rise =ᵐ[turn] univ := by
    filter_upwards [rise_pos] with θ hθ
    exact ⟨fun _ => mem_univ _,fun _ => hθ.ne'⟩
  rw [measure_congr he,turn,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr two_pi_pos

theorem circle_lift (x t θ : ℝ) :
    circleMap x t θ = liftZ (x+t*Real.cos θ) (t*Real.sin θ) := by
  simp only [circleMap,liftZ,Complex.exp_mul_I,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem circle_im (x t θ : ℝ) : (circleMap x t θ).im = t*Real.sin θ := by
  simp [circleMap]

theorem circle_re (x t θ : ℝ) : (circleMap x t θ).re = x+t*Real.cos θ := by
  simp [circleMap]

def light (z : ℂ) := 1+|Real.log (|z.im|)|

theorem circle_light (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Integrable (fun θ => light (circleMap x t θ)) turn := by
  have h := ((integrable_const (Real.log |t|)).fun_add turn_log_sine).abs
  apply ((integrable_const (1:ℝ)).fun_add h).congr
  filter_upwards [turn_sine] with θ hθ
  rw [light,circle_im,abs_mul,Real.log_mul (abs_ne_zero.mpr ht) (abs_ne_zero.mpr hθ)]

theorem circle_nonreal (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ θ ∂turn, (circleMap x t θ).im ≠ 0 := by
  filter_upwards [turn_sine] with θ hθ
  rw [circle_im]
  exact mul_ne_zero ht hθ

theorem arc_reflect {G : ℂ → ℝ} (hs : ∀ z, G (conj z) = G z) (x t θ : ℝ)
    (ht : 0 < t) :
    G (circleMap x t θ) = G (liftZ (x+t*Real.cos θ) (t*rise θ)) ∧
    G (circleMap x (-t) θ) = G (liftZ (x+t*(-Real.cos θ)) (t*rise θ)) := by
  have he (a b : ℝ) : G (liftZ a b) = G (liftZ a |b|) := by
    rcases le_total 0 b with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,← liftZ_conj,hs]
  constructor
  · rw [circle_lift,he,abs_mul,abs_of_pos ht]
  rw [circle_lift,he,abs_mul,abs_neg,abs_of_pos ht,neg_mul,mul_neg]

end Directions.Mantle
