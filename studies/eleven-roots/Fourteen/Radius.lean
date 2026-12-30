/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Chord

/-!
# Normalized real poles attaining fourteen torsion endpoints
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Fourteen

open scoped ComplexConjugate

/-- More than eight nondiametral endpoints after rotating the diameter to the real axis.
The ordinary layer has e = 1. The shifted layer has e = −1. -/
structure Normal (m : ℕ) (e r : ℂ) (V : Finset ℂ) : Prop where
  odd : Odd m
  real : conj r = r
  nz : r ≠ 0
  off : ‖r‖ ≠ 1
  size : 8 < V.card
  power : ∀ x ∈ V, x^(2*m) = e
  partner : ∀ x ∈ V, Chord.partner r x ∈ V
  proper : ∀ x ∈ V, Chord.partner r x ≠ -x
  reflect : ∀ x ∈ V, x⁻¹ ∈ V

def Golden (r : ℂ) : Prop := r^4 - 3*r^2 + 1 = 0

def Secondary (r : ℂ) : Prop :=
  ∃ z : ℂ, IsPrimitiveRoot z 15 ∧ (r^2 = 2 - z - z⁻¹ ∨ r^2*(2 - z - z⁻¹) = 1)

end Fourteen
