module

public import Addenda.Configurations.WitnessProbe

/-!
# Two observers on a common diameter of a 120-gon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PolygonTest

open Directions.Torsion

variable {z p q : ℂ} {i j a b : ℕ}

def eye (z : ℂ) (a : ℕ) := sine z a / sine z 7

theorem half (hz : IsPrimitiveRoot z 120) : z^60 = -1 := by
  have h : (z^60)^2 = (1:ℂ)^2 := by rw [←pow_mul,one_pow];exact hz.pow_eq_one
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem unit (hz : IsPrimitiveRoot z 120) : ‖z‖ = 1 :=
  norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)

theorem sine_conj (hz : IsPrimitiveRoot z 120) (ha : a ≤ 60) :
    conj (sine z a) = -sine z a := by
  have h (i j : ℕ) (he : i+j = 60) : conj (z^i) = -z^j := by
    have hi : ‖z^i‖ = 1 := by rw [norm_pow,unit hz,one_pow]
    apply mul_left_cancel₀ (unit_ne hi)
    rw [unit_conj hi,mul_neg,←pow_add,he,half hz,neg_neg]
  rw [sine,map_add,h a (60-a) (by omega),h (60-a) a (by omega),neg_add,add_comm]

theorem eye_conj (hz : IsPrimitiveRoot z 120) (ha : a ≤ 60) :
    conj (eye z a) = eye z a := by
  rw [eye,map_div₀,sine_conj hz ha,sine_conj hz (by decide),neg_div_neg_eq]

open Polynomial

theorem sine_ne (hz : IsPrimitiveRoot z 120) (ha : sine 3 a % 298801 ≠ 0) : sine z a ≠ 0 := by
  intro ht
  have he : aeval z (sine (X : ℤ[X]) a) = 0 := by simpa only [sine,map_add,map_pow,aeval_X] using ht
  have h := probe hz _ he
  have hk : (↑(sine 3 a : ℕ) : ZMod 298801) = 0 := by
    simpa only [sine,map_add,map_pow,aeval_X,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using h
  exact ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hk))

theorem den (hz : IsPrimitiveRoot z 120) : sine z 7 ≠ 0 := sine_ne hz (by decide +kernel)

theorem eye_ne (hz : IsPrimitiveRoot z 120) (ha : sine 3 a % 298801 ≠ 0) : eye z a ≠ 0 :=
  div_ne_zero (sine_ne hz ha) (den hz)

theorem sine_diff (hz : IsPrimitiveRoot z 120)
    (h : (sine 3 a)^2 % 298801 ≠ (sine 3 b)^2 % 298801) :
    (sine z a)^2 ≠ (sine z b)^2 := by
  intro ht
  have he : aeval z ((sine (X : ℤ[X]) a)^2 - (sine X b)^2) = 0 := by
    simp only [sine,map_sub,map_pow,map_add,aeval_X,sub_eq_zero]
    exact ht
  have hn := probe hz _ he
  apply h
  change (sine 3 a : ℕ)^2 ≡ (sine 3 b : ℕ)^2 [MOD 298801]
  rw [←ZMod.natCast_eq_natCast_iff]
  simpa only [sine,map_sub,map_pow,map_add,aeval_X,sub_eq_zero,Nat.cast_add,Nat.cast_pow,
    Nat.cast_ofNat] using hn

theorem apart (hz : IsPrimitiveRoot z 120) :
    (eye z 28)^2 ≠ (eye z 25)^2 := by
  rw [eye,eye,div_pow,div_pow]
  exact fun h => sine_diff hz (a := 28) (b := 25) (by decide +kernel)
    ((div_left_inj₀ (pow_ne_zero 2 (den hz))).mp h)

theorem off (hz : IsPrimitiveRoot z 120) (ha : a ≤ 60)
    (h : (sine 3 a)^2 % 298801 ≠ (sine 3 7)^2 % 298801) : ‖eye z a‖ ≠ 1 := by
  intro he
  have hi := unit_conj he
  rw [eye_conj hz ha,←pow_two,eye,div_pow,div_eq_one_iff_eq (pow_ne_zero 2 (den hz))] at hi
  exact sine_diff hz h hi

theorem vertex (hz : IsPrimitiveRoot z 120) (i : ℕ) : z^i ∈ roots 120 := by
  rw [mem_roots (by decide),pow_right_comm,hz.pow_eq_one,one_pow]

theorem radial (hz : IsPrimitiveRoot z 120) (ha : a ≤ 60) (hb : b ≤ 60)
    (h₁ : ‖eye z a‖ ≠ 1) (h₂ : ‖eye z b‖ ≠ 1) :
    fan (eye z a) (z^i) = fan (eye z b) (z^j) ↔ row z a b i j = row z b a j i := by
  have h i := roots_unit (by decide : 0 < 120) (vertex hz i)
  rw [←rel_iff (h i) (h j) h₁ h₂,rel,eye_conj hz ha,eye_conj hz hb,eye,eye,row,row]
  rw [pow_add,pow_add,pow_mul',pow_mul']
  field_simp [den hz]
  constructor
  · intro e
    apply mul_left_cancel₀ (den hz)
    linear_combination -e
  · intro e
    linear_combination -(sine z 7) * e

end PolygonTest

end Directions
