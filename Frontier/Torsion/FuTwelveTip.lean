/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelveCompare

/-!
# The involution for the third shape
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six

variable {m : ℕ} {ω x t : ℂ}

def tip (ω t : ℂ) : ℂ := ω-ω^2*(t-t⁻¹)
def dual (ω t : ℂ) : ℂ := ω^2+ω*(t-t⁻¹)
def pole (ω t : ℂ) : Form := ray (tip ω t) (conj (tip ω t))

structure Shape (m : ℕ) (ω t : ℂ) : Prop where
  odd : Odd m
  cube : IsPrimitiveRoot ω 3
  power : ω^m=1
  phase : t^m=1
  off : t^3≠1

namespace Shape
variable (s : Shape m ω t)
include s

theorem pos : 0<m := positive s.odd
theorem twopos : 0<2*m := Nat.mul_pos (by decide) s.pos
theorem nw : ω≠0 := cube_nonzero s.cube
theorem nt : t≠0 := unit_ne (root_unit s.pos s.phase)
theorem third : ω^3=1 := s.cube.pow_eq_one
theorem fourth : ω^4=ω := by linear_combination ω*s.third

theorem mirror : conj (tip ω t)=dual ω t := by
  have hu : conj ω=ω^2 := by simpa using conj_power (i:=1) (j:=2) s.cube (by decide) (by decide)
  have hv : conj (ω^2)=ω := by simpa using conj_power (i:=2) (j:=1) s.cube (by decide) (by decide)
  rw [tip,dual,map_sub,map_mul,map_sub,map_inv₀,hu,hv,←Complex.inv_eq_conj (root_unit s.pos s.phase),
    inv_inv]
  ring

theorem nonzero : tip ω t≠0 := by
  intro h
  have h' := congrArg (conj : ℂ →+* ℂ) h
  rw [s.mirror,map_zero] at h'
  unfold tip at h
  unfold dual at h'
  have : (1:ℂ)=0 := by linear_combination cube_sum s.cube+s.fourth-ω*h-ω^2*h'
  exact one_ne_zero this

theorem regular : ‖tip ω t‖≠1 := by
  intro h
  have he := unit_conj h
  rw [s.mirror] at he
  unfold tip dual at he
  let T := t-t⁻¹
  have hx : T*(ω^2-ω-T)=0 := by
    unfold T
    linear_combination he-(1-(t-t⁻¹)^2)*s.third+(t-t⁻¹)*s.fourth
  rcases mul_eq_zero.mp hx with hx|hx
  · have ht : t^2=1 := by unfold T at hx;have := s.nt;field_simp at hx;linear_combination hx
    exact s.off (by rw [show t=1 from by simpa using halve_power s.odd s.phase 1 ht,one_pow])
  have ht : (t-ω^2)*(t+ω)=0 := by
    unfold T at hx
    have := s.nt
    field_simp at hx
    linear_combination -hx-s.third
  rcases mul_eq_zero.mp ht with h|h
  · exact s.off (by rw [sub_eq_zero.mp h,←pow_mul,mul_comm (2:ℕ),pow_mul,s.third,one_pow])
  exact never_neg s.phase s.power s.odd (eq_neg_of_add_eq_zero_left h)

theorem proper : (pole ω t).Proper := pole_proper s.regular
theorem mixed : (pole ω t).Mixed := pole_mixed s.nonzero

theorem point_one : (pole ω t).Holds 1 ω := by
  rw [pole,s.mirror,ray_iff,tip,dual]
  linear_combination s.third

theorem point_two : (pole ω t).Holds (ω*t^2) (ω^2/t) := by
  rw [pole,s.mirror,ray_iff,tip,dual]
  have := s.nt
  field_simp
  linear_combination (ω^2*t^2+ω*(t^3-t))*s.third

theorem point_three : (pole ω t).Holds (-(ω^2*t)) (ω/t^2) := by
  rw [pole,s.mirror,ray_iff,tip,dual]
  have := s.nt
  field_simp
  linear_combination -(ω^2*t+ω*(t^2-1))*s.third

theorem point_four : (pole ω t).Holds (-(ω/t)) (ω*t) := by
  rw [pole,s.mirror,ray_iff,tip,dual]
  have := s.nt
  field_simp
  linear_combination -(t^2-1)*cube_sum s.cube-(ω*t+t^2-1)*s.third

end Shape
end Panel
end Fu

end Directions.BandGap.Lift
