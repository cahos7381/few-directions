/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuSevenClasses

/-!
# Specializing a cyclotomic identity at six modulo 181
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu.Packing

open Polynomial
open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

local instance prime181 : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩

abbrev K := ZMod 181

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 12000 in
theorem primitive_six : IsPrimitiveRoot (6 : K) 60 := by
  have h : ∀ i : Fin 60, i.val ≠ 0 → (6 : K)^i.val ≠ 1 := by decide +kernel
  exact IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
    fun i hi hi' => h ⟨i,hi'⟩ hi.ne'

theorem specialize {w : ℂ} (hw : IsPrimitiveRoot w 60) {P : ℤ[X]} (h : aeval w P = 0) :
    aeval (6 : K) P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) h
  rw [← cyclotomic_eq_minpoly hw (by decide)] at hd
  obtain ⟨Q,rfl⟩ := hd
  rw [map_mul, ← eval_map_algebraMap, map_cyclotomic,
    (primitive_six.isRoot_cyclotomic (by decide)).eq_zero, zero_mul]

def d (a b : ℕ) : ℕ := (6^a + 181 - 6^b % 181) % 181

def tag (a b c t : ℕ) : ℕ :=
  (d a c * d b t * ((d a t * d b c % 181)^179)) % 181

theorem castD (a b : ℕ) : (d a b : K) = 6^a - 6^b := by
  have h : 6^b % 181 ≤ 6^a + 181 := (Nat.mod_lt _ (by decide : 0 < 181)).le.trans (Nat.le_add_left _ _)
  rw [d,ZMod.natCast_mod,Nat.cast_sub h,Nat.cast_add,ZMod.natCast_self,ZMod.natCast_mod]
  norm_num

theorem castTag (a b c t : ℕ) :
    (tag a b c t : K) = (6^a-6^c)*(6^b-6^t)*(((6^a-6^t)*(6^b-6^c))^179) := by
  rw [tag,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_mul,
    Nat.cast_mul,castD,castD,castD,castD]

theorem tag_eq {a b c t x y z v : ℕ} (h : (tag a b c t : K) = tag x y z v) :
    tag a b c t = tag x y z v := by
  have ht (i j k l) : tag i j k l < 181 := Nat.mod_lt _ (by decide)
  have he := congrArg ZMod.val h
  rwa [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (ht ..),
    Nat.mod_eq_of_lt (ht ..)] at he

theorem power_cancel {u v a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : u*b=v*a) :
    u*a^179=v*b^179 := by
  have hf (x : K) (hx : x ≠ 0) : x^179*x=1 := by
    rw [← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one hx
  apply mul_right_cancel₀ (mul_ne_zero ha hb)
  calc
    u*a^179*(a*b) = u*b*(a^179*a) := by ring
    _ = v*a*(b^179*b) := by rw [hf _ ha,hf _ hb,h]
    _ = v*b^179*(a*b) := by ring

end Directions.BandGap.Lift.Fu.Packing
