module

public import Addenda.Results.JamisonAngleGrid
public import Addenda.Results.JamisonPairMinimum
public import Directions.Occupancy.Approximation

/-!
# One-turn representatives and a monotone stereographic projection
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


open Approximation (turn_add turn_eq turn_int phase_turn)

def point (a : ℝ) := Approximation.turn a

theorem point_add (a b : ℝ) : point (a+b)=point a*point b := turn_add a b

theorem point_unit (a : ℝ) : ‖point a‖=1 := by
  simp [point,Approximation.turn,Complex.norm_exp]

theorem point_zero : point 0=1 := by simp [point,Approximation.turn]

theorem point_sub (a b : ℝ) : point (a-b)=point a/point b := by
  apply (eq_div_iff (unit_ne (point_unit b))).mpr
  rw [←point_add,sub_add_cancel]

theorem point_fract (a : ℝ) : point (Int.fract a)=point a :=
  turn_eq.mpr ⟨-⌊a⌋,by rw [Int.fract,Int.cast_neg,sub_eq_add_neg]⟩

theorem point_eq : point a=point b ↔ Int.fract a=Int.fract b := by
  refine ⟨fun h => ?_,fun h => by rw [←point_fract a,h,point_fract]⟩
  obtain ⟨k,rfl⟩ := turn_eq.mp h
  rw [Int.fract_add_intCast]

theorem point_iff (ha : a∈Set.Ico (0:ℝ) 1) (hb : b∈Set.Ico (0:ℝ) 1) :
    point a=point b ↔ a=b := by
  rw [point_eq,Int.fract_eq_self.mpr ha,Int.fract_eq_self.mpr hb]

theorem point_pow (a : ℝ) (n : ℕ) : point a^n=point (n*a) := by
  induction n with
  | zero => simp [point_zero]
  | succ n ih => rw [pow_succ,ih,←point_add,Nat.cast_succ,add_mul,one_mul]

theorem point_root (hN : 0<N) (z : ℤ) : point ((z:ℝ)/N) ∈ roots N := by
  rw [mem_roots hN,point_pow,mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]
  exact turn_int z

def rad (a : ℝ) := pi*a-pi/2

theorem rad_mem (ha : a∈Set.Ioo (0:ℝ) 1) : rad a∈Set.Ioo (-(pi/2)) (pi/2) := by
  unfold rad
  have := mul_pos Real.pi_pos ha.1
  have := mul_lt_mul_of_pos_left ha.2 Real.pi_pos
  constructor <;> linarith

theorem chart_point (ha : a∈Set.Ioo (0:ℝ) 1) :
    chart (-point a)=Real.tan (rad a) := by
  have he : -point a=cexp (((2*rad a:ℝ):ℂ)*I) := by
    rw [show -point a=point a/(-1) by rw [div_neg,div_one],←exp_pi_mul_I,point,Approximation.turn,
      ←Complex.exp_sub]
    unfold rad
    push_cast
    congr 1;ring
  have hc := (Real.cos_pos_of_mem_Ioo (rad_mem ha)).ne'
  rw [chart,he,exp_ofReal_mul_I_im,exp_ofReal_mul_I_re,Real.sin_two_mul,Real.cos_two_mul,
    Real.tan_eq_sin_div_cos,show 1+(2*Real.cos (rad a)^2-1)=2*Real.cos (rad a)^2 by ring]
  field_simp

end Turn.Copy

end Directions
