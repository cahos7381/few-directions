/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Finite neighbourhoods are measured on an arbitrary finite sample.
The actual neighbourhoods of the origin may be infinite. -/

def offsets (q : ℂ) (H n : ℕ) := (digits H q n).image fun x => x/q^n

structure Frame (q : ℂ) (n D P : ℕ) (B : Finset ℂ) where
  small : ℂ → Prop
  large : ℂ → Prop
  zero : small 0
  neg : ∀ x, small x → small (-x)
  enlarge : ∀ x, small x → large x
  opposite : ∀ x, large x → large (-x)
  cover : ∃ f : ℂ → Fin D, ∀ x, large x → ∀ y, large y → f x=f y → small (x-y)
  control : ∀ b∈B, ∀ c∈B, ∀ x, small (q^n*x) → large (x+b-c)
  sparse : ∀ S : Finset ℂ, S⊆B → (∀ b∈S, ∀ c∈S, small (q^n*(b-c))) → S.card ≤ P

end LocalSize

end ComplexGap

end Directions.Critical
