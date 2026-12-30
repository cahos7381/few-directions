/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Diagonal

/-!
# Finite residue tests for two mixed lines and the negative diagonal
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Witt
open Reduction
variable {κ : Type} [Field κ] [CharP κ 2] {ρ : Integers →+* κ}
variable {σ : ℂ ≃+* ℂ}
variable {a b c d e f s r q U T J P : κ}

set_option maxRecDepth 8192

set_option maxHeartbeats 2000000 in
theorem negative_residue₁ (hs : s^4+s^3+s^2+s+1=0)
    (hu : U^2+U=s^3+s) (hb : b^2+(s^2+s+1)*b=s^2+1)
    (h : third s (b+U)=third s (b+s^2+s+1+U)) : False := by
  unfold third at h
  grind (ringSteps := 800000)

set_option maxHeartbeats 2000000 in
theorem negative_residue₂ (hs : s^4+s^3+s^2+s+1=0)
    (hu : U^2+U=s^3+s+1) (hb : b^2+(s^3+s^2)*b=s)
    (h : third s (b+U)=third s (b+s^3+s^2+U)) : False := by
  unfold third at h
  grind (ringSteps := 800000)

set_option maxHeartbeats 8000000 in
theorem negative_residue₃ (hs : s^7+s^4+1=0)
    (hu : U^2+U=s^5+s^4+s^3+s^2) (hb : b^2+s^5*b=s^6+s^3+s^2+s)
    (h : third s (b+U)=third s (b+s^5+U)) : False := by
  unfold third at h
  grind (ringSteps := 3600000)

end Witt

end Cotangent
