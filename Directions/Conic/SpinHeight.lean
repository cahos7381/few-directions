module

public import Directions.Conic.SpinDrift

/-!
# A strict change of cotangent away from an empty interval of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

def value (x y : ℂ) (v : ℂ) : ℝ := -det x y * chart (-v)

theorem chart_quot (h : det x z≠0) :
    chart (-(code z/code x)) = -(x.re*z.re+x.im*z.im)/det x z := by
  have hi : (conj x*z).im=det x z := by simp [det];ring
  have hr : (conj x*z).re=x.re*z.re+x.im*z.im := by simp
  have hc : code z/code x=code (conj x*z) := by
    rw [code_mul,show code (conj x)=(code x)⁻¹ by simp [code],div_eq_mul_inv,mul_comm]
  rw [hc,chart_inverse_slope (hi ▸ h : (conj x*z).im≠0),hi,hr]

theorem rise (h : det x y≠0) (hz : z≠0) (hs : 0<det x z * det y z) :
    value x y (code z/code x) < value x y (code z/code y) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hs.ne'
  rw [value,value,chart_quot ha,chart_quot hb]
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ hs.le
  have he := mul_pos (sq_pos_of_ne_zero h) (normSq_pos.mpr hz)
  rw [normSq_apply] at he
  apply lt_of_lt_of_eq he
  field_simp
  unfold det
  ring

end Turn

end Directions
