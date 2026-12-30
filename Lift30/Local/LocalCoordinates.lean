/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowRows

/-!
# A countable projective frame over the field of the clock
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift

namespace Projective

variable {K : Type*} [Field K]

/-- An invertible matrix written by rows. -/
abbrev Matrix (K : Type*) [Field K] :=
  {p : (K × K) × (K × K) // p.1.1*p.2.2-p.1.2*p.2.1 ≠ 0}

def act (m : Matrix K) (p : K × K) : K × K :=
  (m.val.1.1*p.1 + m.val.1.2*p.2, m.val.2.1*p.1 + m.val.2.2*p.2)

def Ray (a b : K × K) : Prop := ∃ c : K, c ≠ 0 ∧ a = c • b

end Projective

open Projective

/-- All the frame changes and coordinates are countable-valued. In particular
their fibres are measurable without choosing a topology on the coefficient field. -/
structure LocalCoordinates {Ω : Type*} [MeasurableSpace Ω]
    (F : Rank.Flow Ω) (μ : Measure Ω) {K : Type*} [Field K]
    (Q D : Ω → ℤ → K × K) (g : Ω → Projective.Matrix K) : Prop where
  q_sets : ∀ i p, MeasurableSet {ω | Q ω i = p}
  d_sets : ∀ j p, MeasurableSet {ω | D ω j = p}
  g_sets : ∀ A, MeasurableSet {ω | g ω = A}
  zero : ∀ᵐ ω ∂μ, Q ω 0 = 0
  free : ∀ᵐ ω ∂μ, Tail.Free (Q ω)
  nonzero : ∀ᵐ ω ∂μ, ∀ j, D ω j ≠ 0
  reads : ∀ᵐ ω ∂μ, ∀ j i k, F.Swap ω j i k → Ray (Q ω i - Q ω k) (D ω j)
  fibers : ∀ᵐ ω ∂μ, ∀ S : Set ℤ, (∀ j ∈ S, ∃ i l, F.Swap ω j i l) →
    (∀ j ∈ S, ∀ k ∈ S, Ray (D ω j) (D ω k)) → S.Finite
  total : ∀ᵐ ω ∂μ, ∀ j, ∃ k i l, F.Swap ω k i l ∧ D ω j = D ω k
  spatial : ∀ a, ∀ᵐ ω ∂μ, (∀ j, D (F.space.move a ω) j = D ω j) ∧
    g (F.space.move a ω) = g ω ∧
    ∃ c : K, c ≠ 0 ∧ ∀ i, Q (F.space.move a ω) i = c • (Q ω (i+a) - Q ω a)
  temporal : ∀ᵐ ω ∂μ, (∀ j, Ray (D (F.time.pos ω) j) (act (g ω) (D ω (1+j)))) ∧
    ∃ (c : K) (b : K × K), c ≠ 0 ∧ ∀ i,
      Q (F.time.pos ω) (F.rank ω 1 i) = c • act (g ω) (Q ω i) + b

end Directions.BandGap.Lift
