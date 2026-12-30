module

public import Addenda.Asymptotics.Escape28Gram
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact weighted triangular moments for the radial spectral tests
-/

@[expose] public section
noncomputable section

open MeasureTheory Real
open scoped Real

namespace Directions.BandGap.Escape28.Spectral

def F (W x : ℝ) := x^4*(2*W*(1-W+W*x^2))

def moment (W : ℝ) (i j : ℕ) :=
  2*∫ x in (0:ℝ)..1, F W x*x^i*(∫ y in (0:ℝ)..x, F W y*y^j)

def lo (W : ℝ) := 2*W*(1-W)
def hi (W : ℝ) := 2*W^2

def axis (W : ℝ) (i : ℕ) := lo W/((i:ℝ)+5)+hi W/((i:ℝ)+7)

def entry (W : ℝ) (i j : ℕ) :=
  2*(lo W/((j:ℝ)+5)*axis W (i+(j+5))+hi W/((j:ℝ)+7)*axis W (i+(j+7)))

theorem int_power (W x : ℝ) (i : ℕ) :
    (∫ y in (0:ℝ)..x, F W y*y^i) =
      lo W/((i:ℝ)+5)*x^(i+5)+hi W/((i:ℝ)+7)*x^(i+7) := by
  have he (y : ℝ) : F W y*y^i = lo W*y^(i+4)+hi W*y^(i+6) := by
    unfold F lo hi
    rw [pow_add,pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  · simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_ofNat]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem int_axis (W : ℝ) (i : ℕ) : (∫ y in (0:ℝ)..1, F W y*y^i) = axis W i := by
  simp only [int_power,one_pow,mul_one,axis]

theorem moment_eval (W : ℝ) (i j : ℕ) : moment W i j = entry W i j := by
  have he (x : ℝ) :
      F W x*x^i*(∫ y in (0:ℝ)..x, F W y*y^j) =
      lo W/((j:ℝ)+5)*(F W x*x^(i+(j+5))) + hi W/((j:ℝ)+7)*(F W x*x^(i+(j+7))) := by
    rw [int_power,pow_add x i,pow_add x i]
    ring
  unfold moment entry
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,int_axis,int_axis]
  all_goals apply Continuous.intervalIntegrable; unfold F; fun_prop

theorem norm_test : (∫ x in (0:ℝ)..1, (x^4)^2) = 1/9 := by
  simp_rw [← pow_mul,integral_pow]
  norm_num

theorem sqrt_pi_lower : 177/100 < √π := by
  have h₁ : √(2:ℝ) ≤ 141422/100000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₂ : √(2+√(2:ℝ)) ≤ 184777/100000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h₁]⟩
  have h₃ : √(2+√(2+√(2:ℝ))) ≤ 196158/100000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h₂]⟩
  have h₄ : √(2+√(2+√(2+√(2:ℝ)))) ≤ 199038/100000 :=
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h₃]⟩
  have hs := sin_lt (show 0 < π / 2 ^ (4+2 : ℕ) by positivity)
  rw [sin_pi_over_two_pow_succ] at hs
  norm_num [sqrtTwoAddSeries] at hs
  have h₅ : 49/500 ≤ √(2-√(2+√(2+√(2+√(2:ℝ))))) :=
    le_sqrt_of_sq_le (by linarith only [h₄])
  have hp : (177/100:ℝ)^2 < π := by linarith only [hs,h₅]
  exact lt_of_not_ge fun h => hp.not_ge (sqrt_le_iff.mp h).2

end Directions.BandGap.Escape28.Spectral
