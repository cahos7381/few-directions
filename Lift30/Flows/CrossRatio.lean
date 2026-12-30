module

public import Mathlib.Algebra.Field.Basic

/-! # The projective cross-ratio of four finite clock values -/

@[expose] public section

namespace Lift30

/-- Order convention for projective clock coordinates. -/
def crossRatio {K : Type*} [Field K] (a b c d : K) : K :=
  ((a - c) * (b - d)) / ((a - d) * (b - c))

variable {L I J : Type*} [Field L]

/-- The geometric input only concerns the time components of solutions of
the linearized incidence equations. No hypothesis on independent variables
or a nonsingular Jacobian is needed here. -/
def ClockRigidity (v : I → L) (t : J → L) (E : I → I → J → Prop) : Prop :=
  ∀ (A B : I → L) (d : J → L),
    (∀ i j k, E i j k → B i - B j - t k * (A i - A j) = (v i - v j) * d k) →
      ∃ a b c : L, ∀ k, d k = a + b * t k + c * (t k)^2

end Lift30
