/-
Few Directions Project. Apache-2.0.
Adapted for the standalone proof on rational cotangents.
-/
module

public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Roots of unity and elementary polynomial identities
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Cotangent

theorem unit_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := fun h => by simp [h] at hz

theorem unit_conj {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  simp [Complex.mul_conj', hz]

def roots (h : ℕ) : Finset ℂ := Polynomial.nthRootsFinset h (1 : ℂ)

variable {h : ℕ} {x y c : ℂ}

theorem mem_roots (hh : 0 < h) : x ∈ roots h ↔ x ^ h = 1 :=
  Polynomial.mem_nthRootsFinset hh _

theorem roots_unit (hh : 0 < h) (hx : x ∈ roots h) : ‖x‖ = 1 :=
  norm_eq_one_of_pow_eq_one ((mem_roots hh).mp hx) hh.ne'

theorem mul_mem_roots (hh : 0 < h) (hx : x ∈ roots h) (hy : y ∈ roots h) :
    x * y ∈ roots h := by
  rw [mem_roots hh, mul_pow, (mem_roots hh).mp hx, (mem_roots hh).mp hy, mul_one]

theorem one_mem_roots (hh : 0<h) : (1:ℂ)∈roots h := by rw [mem_roots hh,one_pow]

theorem inv_mem_roots (hh : 0<h) (hx : x∈roots h) : x⁻¹∈roots h := by
  rw [mem_roots hh,inv_pow,(mem_roots hh).mp hx,inv_one]

def code (p : ℂ) := p/conj p

namespace Apex

def edge (j : ℕ) : ℂ := exp (2*Real.pi*I / (j : ℂ))

variable {j : ℕ}

theorem edge_root (hj : 0 < j) : IsPrimitiveRoot (edge j) j :=
  isPrimitiveRoot_exp _ hj.ne'

end Apex

namespace Grid

variable {K : Type*} [Field K]

theorem quadratic_vanish {a b c x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a * x ^ 2 + b * x + c = 0)
    (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a * (x + y) + b = 0 :=
    (mul_eq_zero.mp (show (x - y) * (a * (x + y) + b) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  have h2 : a * (x + z) + b = 0 :=
    (mul_eq_zero.mp (show (x - z) * (a * (x + z) + b) = 0 by
      linear_combination hx - hz)).resolve_left (sub_ne_zero.mpr hxz)
  have ha : a = 0 := (mul_eq_zero.mp (show a * (y - z) = 0 by
    linear_combination h1 - h2)).resolve_right (sub_ne_zero.mpr hyz)
  subst a
  simp only [zero_mul, zero_add] at h1 hx
  subst b
  exact ⟨rfl, rfl, by simpa using hx⟩

end Grid

namespace Polar

theorem injective_power {h e : ℕ} {x y : ℂ} (hh : 0 < h) (he : e.Coprime h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hxy : x^e = y^e) : x = y := by
  have hy' := unit_ne (roots_unit hh hy)
  have hp : (x/y)^e = 1 := by rw [div_pow,hxy,div_self (pow_ne_zero _ hy')]
  have hq : (x/y)^h = 1 := by rw [div_pow,(mem_roots hh).mp hx,(mem_roots hh).mp hy,div_one]
  exact (div_eq_one_iff_eq hy').mp (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp)
      (orderOf_dvd_of_pow_eq_one hq)).trans (dvd_of_eq he.gcd_eq_one))))

theorem half_sign {m : ℕ} {x : ℂ} (hm : 0 < m) (hx : x ∈ roots (2*m)) :
    x^m = 1 ∨ x^m = -1 := by
  rw [←sq_eq_one_iff,←pow_mul,mul_comm]
  exact (mem_roots (by omega)).mp hx

end Polar

end Cotangent
