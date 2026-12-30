module

public import Lift30.Background.Orders.LayerArcSetup

/-!
# Angles of powers and nearest lifts of a point on the unit circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


theorem angle_cos (hg : ‖g‖=1) : angle g=Real.arccos g.re := by
  rw [←cos_angle hg]
  exact (Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _)).symm

theorem angle_inv (hg : ‖g‖=1) : angle g⁻¹=angle g := by
  rw [angle_cos (by rw [norm_inv,hg,inv_one]),angle_cos hg,←conj_unit hg,conj_re]

theorem angle_le_of_re (hx : ‖x‖=1) (hy : ‖y‖=1) (he : y.re≤x.re) : angle x≤angle y := by
  rw [angle_cos hx,angle_cos hy]
  exact Real.arccos_le_arccos he

theorem re_le_of_angle (hx : ‖x‖=1) (hy : ‖y‖=1) (he : angle x≤angle y) : y.re≤x.re := by
  rw [←cos_angle hy,←cos_angle hx]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_arg_le_pi _) he

theorem angle_raise (hg : ‖g‖=1) (h : ℕ) : angle (g^h)≤h*angle g := by
  by_cases he : (h:ℝ)*angle g≤pi
  · have ha : 0≤angle g := abs_nonneg _
    rw [angle_cos (by rw [norm_pow,hg,one_pow]),pow_real hg,Real.arccos_cos (by positivity) he]
  exact (abs_arg_le_pi _).trans (le_of_not_ge he)

def liftAngle (g : ℂ) (h : ℕ) := Complex.exp (((g.arg/(h:ℝ):ℝ):ℂ)*I)

theorem lift_norm (g : ℂ) (h : ℕ) : ‖liftAngle g h‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem lift_power (hg : ‖g‖=1) (hh : 0<h) : liftAngle g h^h=g := by
  have he := norm_mul_exp_arg_mul_I g
  rw [hg,ofReal_one,one_mul] at he
  rw [liftAngle,←exp_natCast_mul,←mul_assoc]
  have hm : (h:ℂ)*((g.arg/(h:ℝ):ℝ):ℂ)=(g.arg:ℂ) := by
    push_cast
    field_simp
  rwa [hm]

theorem lift_phase (hh : 0<h) (g : ℂ) : angle (liftAngle g h)=angle g/h := by
  have hp : (1:ℝ)≤h := by exact_mod_cast hh
  have hu : 0≤angle g := abs_nonneg _
  have hl : angle g/h≤pi := (div_le_self hu hp).trans (abs_arg_le_pi g)
  rw [angle_cos (lift_norm ..),liftAngle,Complex.exp_ofReal_mul_I_re,
    ←Real.cos_abs,abs_div,abs_of_nonneg (by positivity : 0≤(h:ℝ))]
  exact Real.arccos_cos (by positivity) hl

end Turn.Wheel

end Directions
