module

public import Addenda.Configurations.ShoreWeak

/-!
# Uniform control of the truncated negative logarithm of the gradient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Wolff MeasureTheory
variable {u : ℂ → ℝ} {R M ε : ℝ}

theorem jamison_negative_gradient (hu : ContDiff ℝ 2 u) (hR : 0 < R) (hM : 0 < M)
    (hx : ∀ z ∈ Q (R+2), |dx u z| ≤ M) (hy : ∀ z ∈ Q (R+2), |dy u z| ≤ M)
    (hl : ∀ z ∈ Q (R+2), 0 ≤ lap u z) (hε : 0 < ε) :
    (∫ z in Q R, neglog (max ε (max |dx u z| |dy u z|)) * lap u z) ≤ halfBound R M :=
  weak_entropy hu hR hM hx hy hl hε

end Directions
