module

public import Lift30.Background.Orders.Corona28Seeds
public import Lift30.Background.Orders.Corona28Sharp
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Circle phases modulo rational multiples of a full turn

A rational linear functional taking 1 to 1 gives a real coordinate on
the torsion-free quotient. Its order need not be the angular order.
Equality and finite cardinalities in that quotient are intrinsic.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q R S T B D E : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ}

namespace Free

def dual : ℝ →ₗ[ℚ] ℚ :=
  (Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ)≠0)).choose

theorem dual_one : dual 1 = 1 :=
  (Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℝ)≠0)).choose_spec

theorem dual_cast (q : ℚ) : dual (q:ℝ) = q := by
  rw [←Rat.smul_one_eq_cast, map_smul, dual_one, smul_eq_mul, mul_one]

def free (x : ℝ) : ℝ := x - (dual x : ℝ)

theorem free_add (x y : ℝ) : free (x+y) = free x + free y := by
  simp only [free,map_add,Rat.cast_add]
  ring

theorem free_eq {x y : ℝ} : free x = free y ↔ ∃ q:ℚ, x-y = (q:ℝ) := by
  constructor
  · intro he
    refine ⟨dual x-dual y,?_⟩
    unfold free at he
    rw [Rat.cast_sub]
    linarith
  · rintro ⟨q,hq⟩
    have hd := congrArg dual hq
    rw [map_sub,dual_cast] at hd
    rw [← hd,Rat.cast_sub] at hq
    unfold free
    linarith

def orbit (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*Real.pi*I))

theorem orbit_add (x y : ℝ) : orbit (x+y) = orbit x * orbit y := by
  rw [orbit,ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem orbit_eq {x y : ℝ} :
    free x = free y ↔ ∃ h:ℕ, 0<h ∧ orbit x ^ h = orbit y ^ h := by
  rw [free_eq]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q.den,q.den_pos,?_⟩
    rw [orbit,orbit,←exp_natCast_mul,←exp_natCast_mul,exp_eq_exp_iff_exists_int]
    refine ⟨q.num,?_⟩
    rw [Rat.cast_def,eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)] at hq
    have hc := congrArg Complex.ofReal hq
    push_cast at hc
    rw [←hc]
    ring
  · rintro ⟨h,hh,he⟩
    rw [orbit,orbit,←exp_natCast_mul,←exp_natCast_mul,exp_eq_exp_iff_exists_int] at he
    obtain ⟨m,hm⟩ := he
    refine ⟨(m:ℚ)/h,ofReal_injective ?_⟩
    push_cast
    have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz : (2 : ℂ) * Real.pi * I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hh.ne')]
    apply mul_right_cancel₀ hz
    linear_combination hm

def theta (z : ℂ) := z.arg / (2*Real.pi)

theorem orbit_theta (hz : ‖z‖=1) : orbit (theta z) = z := by
  have he := norm_mul_exp_arg_mul_I z
  rw [hz,ofReal_one,one_mul] at he
  unfold orbit theta
  push_cast
  rw [←mul_assoc,div_mul_cancel₀ _ (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))]
  exact he

end Free

open Free

/-- A real additive coordinate on the circle modulo rational angles. -/
def phase (z : ℂ) : ℝ := free (theta z)

theorem phase_eq (ha : ‖a‖=1) (hb : ‖b‖=1) :
    phase a = phase b ↔ ∃ h:ℕ, 0<h ∧ a^h=b^h := by
  rw [phase,phase,orbit_eq,orbit_theta ha,orbit_theta hb]

theorem phase_mul (ha : ‖a‖=1) (hb : ‖b‖=1) :
    phase (a*b) = phase a + phase b := by
  have hab : ‖a*b‖=1 := by rw [norm_mul,ha,hb,one_mul]
  rw [phase,phase,phase,←free_add,orbit_eq]
  refine ⟨1,by decide,?_⟩
  rw [orbit_add,orbit_theta ha,orbit_theta hb,orbit_theta hab]

@[simp] theorem phase_one : phase 1 = 0 := by
  have he := phase_mul (a:=1) norm_one (b:=1) norm_one
  rw [mul_one] at he
  linarith

theorem phase_neg (ha : ‖a‖=1) : phase (-a) = phase a := by
  refine (phase_eq (by rw [norm_neg,ha]) ha).mpr ⟨2,by decide,?_⟩
  simp

theorem phase_div (ha : ‖a‖=1) (hb : ‖b‖=1) :
    phase (a/b) = phase a - phase b := by
  have hb' : b≠0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
  have he := phase_mul (a:=a/b) (by rw [norm_div,ha,hb,div_one]) hb
  rw [div_mul_cancel₀ _ hb'] at he
  linarith

theorem phase_pow (ha : ‖a‖=1) (k : ℕ) : phase (a^k) = k * phase a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,phase_mul (by rw [norm_pow,ha,one_pow]) ha, ih]
    push_cast
    ring

theorem aperiodic_iff (ha : ‖a‖=1) : Aperiodic a ↔ phase a ≠ 0 := by
  rw [←phase_one,ne_eq,phase_eq ha norm_one]
  simp [Aperiodic]

end Directions.Corona
