module

public import Directions.Conic.CompassSingle

/-!
# Comparing real parts with multiples of the unsigned argument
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

open Real (pi)
variable {α β δ : ℝ}

def angle (g : ℂ) := |g.arg|

theorem cos_angle (hg : ‖g‖=1) : Real.cos (angle g)=g.re := by
  rw [angle,Real.cos_abs,Complex.cos_arg (unit_ne hg),hg,div_one]

theorem pow_real (hg : ‖g‖=1) (j : ℕ) :
    (g^j).re=Real.cos (j*angle g) := by
  have hh := norm_mul_exp_arg_mul_I g
  rw [hg,ofReal_one,one_mul] at hh
  have he : (j:ℝ)*angle g=|(j:ℝ)*g.arg| := by rw [angle,abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℝ))]
  rw [he,Real.cos_abs,←Complex.exp_ofReal_mul_I_re,ofReal_mul,ofReal_natCast,mul_assoc,
    Complex.exp_natCast_mul,hh]

theorem angle_range (hg : ‖g‖=1) (hh : g≠1) (hi : g^2≠1) :
    0<angle g ∧ angle g<pi := by
  have h₀ : g.arg≠0 := by
    intro h
    have hv := cos_angle hg
    rw [angle,h,abs_zero,Real.cos_zero] at hv
    exact (real_lt hg hh).ne hv.symm
  refine ⟨abs_pos.mpr h₀,abs_lt.mpr ⟨neg_pi_lt_arg g,?_⟩⟩
  apply lt_of_le_of_ne (arg_le_pi g)
  intro h
  apply hi
  have he : g=conj g := Complex.ext (conj_re _).symm (by
    rw [conj_im,(arg_eq_pi_iff.mp h).2,neg_zero])
  rw [pow_two]
  exact (congrArg (g*·) he).trans (unit_conj hg)

theorem Distinct.range (hd : Distinct g n) (hg : ‖g‖=1) (hn : 3≤n) :
    0<angle g ∧ angle g<pi :=
  angle_range hg (by simpa only [pow_one] using hd 1 (by omega) (by omega))
    (hd 2 (by omega) (by omega))

theorem opp_cos (hg : ‖g‖=1) (j : ℕ) :
    (g^j).re=(-1)^j*Real.cos (j*(pi-angle g)) := by
  rw [pow_real hg,show (j:ℝ)*angle g=j*pi-j*(pi-angle g) by ring,
    Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi,zero_mul,add_zero]

end Turn.Shapes

end Directions
