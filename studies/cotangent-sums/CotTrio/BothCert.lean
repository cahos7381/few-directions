/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Shift

/-!
# Third difference obstructions with both diagonal signs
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

set_option maxHeartbeats 1800000 in
theorem both_cert₁ (hs : s^6+s^4+s^3+s+1=0) (hu : U^2+U=s+1)
    (h : posThird s ((s+1)*U)=negThird s ((s+1)*(U+s^2))) : False := by
  unfold posThird negThird at h
  grind (ringSteps := 800000)

set_option maxHeartbeats 1800000 in
theorem both_cert₂ (hs : s^5+s^2+1=0) (hu : U^2+U=s^2+s)
    (h : posThird s ((s+1)*U)=third s (s^4+s^2+U)) : False := by
  unfold posThird third at h
  grind (ringSteps := 800000)

set_option maxHeartbeats 1800000 in
theorem both_cert₃ (hs : s^5+s^3+s^2+s+1=0) (hu : U^2+U=s^4)
    (h : posThird s ((s+1)*U)=negThird s ((s+1)*(U+s^2))) : False := by
  unfold posThird negThird at h
  grind (ringSteps := 800000)

end Witt

end Cotangent

