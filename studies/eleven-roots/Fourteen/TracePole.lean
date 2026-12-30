/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Paired

/-!
# A pole parametrized by an arbitrary primitive root of order six times an integer
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord
open scoped ComplexConjugate

namespace TracePole

variable {q h : ℕ} {z : ℂ}

def r (z : ℂ) := z + z⁻¹
def graph (z : ℂ) := ray (r z) (r z)

theorem real (hz : ‖z‖=1) : conj (r z) = r z := by
  rw [r,map_add,map_inv₀,← Complex.inv_eq_conj hz,inv_inv,add_comm]

theorem nz (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : r z ≠ 0 := by
  have he : z ≠ 0 := hz.ne_zero (by omega)
  intro h
  have hs : z^2+1=0 := by
    rw [r] at h
    field_simp at h
    linear_combination h
  apply hz.pow_ne_one_of_pos_of_lt (by decide : (4:ℕ)≠0) (by omega)
  linear_combination (z^2-1)*hs

theorem off (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : ‖r z‖ ≠ 1 := by
  have he : z ≠ 0 := hz.ne_zero (by omega)
  have hu : ‖z‖=1 := norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  intro h
  have hs := unit_conj h
  rw [real hu,r] at hs
  field_simp at hs
  apply hz.pow_ne_one_of_pos_of_lt (by decide : (6:ℕ)≠0) (by omega)
  linear_combination (z^2-1)*hs

theorem no_golden (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : ¬ Golden (r z) := by
  have he : z ≠ 0 := hz.ne_zero (by omega)
  intro h
  rw [Golden,r] at h
  field_simp at h
  apply hz.pow_ne_one_of_pos_of_lt (by decide : (10:ℕ)≠0) (by omega)
  linear_combination (z^2-1)*h

theorem proper (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : (graph z).Proper := by
  have hu : ‖z‖=1 := norm_eq_one_of_pow_eq_one hz.pow_eq_one (by omega)
  simpa only [real hu,graph] using pole_proper (off hq hz)

theorem mixed (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : (graph z).Mixed :=
  ⟨Or.inr (nz hq hz), Or.inl one_ne_zero⟩

theorem opposite (z : ℂ) : (graph z).Holds 1 (-1) :=
  ray_iff.mpr (by ring)

theorem cubic (hz : z ≠ 0) : (graph z).Holds z (-(z⁻¹)^3) := by
  apply ray_iff.mpr
  rw [r]
  field_simp
  ring

theorem sector {u : ℂ} (hu : u^2-u+1=0) (hz : z ≠ 0) :
    (graph z).Holds (u*z) (u*z⁻¹) := by
  apply ray_iff.mpr
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hz,mul_one,r]
  linear_combination (z+z⁻¹)*hu

theorem half (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) : z^(3*q) = -1 := by
  have he : (z^(3*q))^2=1 := by rw [← pow_mul,show 3*q*2=6*q by omega,hz.pow_eq_one]
  exact (sq_eq_one_iff.mp he).resolve_left (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))

theorem sectors (hq : 3 ≤ q) (hz : IsPrimitiveRoot z (6*q)) :
    (z^q)^2-z^q+1=0 ∧ (z^(5*q))^2-z^(5*q)+1=0 := by
  have H : z^(3*q) = -1 := half hq hz
  have hl : (z^q)^3= -1 := by rw [←pow_mul,mul_comm,H]
  have hr : (z^(5*q))^3= -1 := by
    rw [←pow_mul,show 5*q*3=3*q+6*q*2 by omega,pow_add,pow_mul z (6*q),hz.pow_eq_one,H]
    norm_num
  have ha : z^q ≠ -1 := by
    rw [← H]
    exact fun h => by have := hz.pow_inj (by omega) (by omega) h;omega
  have hb : z^(5*q) ≠ -1 := by
    rw [← H]
    exact fun h => by have := hz.pow_inj (by omega) (by omega) h;omega
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination hl
  apply mul_left_cancel₀ (sub_ne_zero.mpr hb)
  linear_combination hr

end TracePole

end Fourteen
