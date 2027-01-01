/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.GLLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

/-- A family of nonnegative statistics with a common entropy bound.
The statistics may decrease after moving to the larger set. -/
structure Certificate (B : Finset (Grid d)) (A : Finset ℂ) (e m : ℕ) (C ρ : ℝ) where
  target : Finset ℂ
  bound : target.card≤A.card+e
  move : B → ℂ → ℂ
  injective : ∀ i, Function.Injective (move i)
  into : ∀ i,A.image (move i)⊆target
  input : Grid d → ℂ → ℝ
  output : Grid d → ℂ → ℝ
  nonneg : ∀ n, ∀ x∈A, 0≤ input n x
  capacity : ∀ (U : Finset (Grid d)) (z : Grid d),
    ∑ n∈U, ∑ x∈A,input (n-z) x ≤ (m:ℝ)*A.card*log A.card
  change : ∀ i : B, ∀ n, ∑ x∈A, |output (n+i.val) (move i x) - input n x| ≤ C*e
  deficit : ∀ n, ∑ x∈A, max ((m:ℝ)*ρ-input (n-corner m n) x) 0 ≤
    C*((A.card:ℝ)+(m:ℝ)^2*e)

def tagOf (f : Grid d → ℂ → ℝ) (U : Finset (Grid d)) (m : ℕ) (level : ℝ)
    (n : Grid d) (x : ℂ) := U.filter fun z => level≤f (n-corner m z) x

theorem tag_subset (f : Grid d → ℂ → ℝ) (U : Finset (Grid d)) (m : ℕ) (level : ℝ)
    (n : Grid d) (x : ℂ) : tagOf f U m level n x ⊆ U := filter_subset ..

variable (h : Certificate B A e m C ρ)

def Certificate.good (U : Finset (Grid d)) (level : ℝ) (n : Grid d) (x : ℂ) :=
  ∀ i : B, tagOf h.input U m level n x =
    tagOf h.output U m level (n+i.val) (h.move i x)

def Certificate.inputs (U : Finset (Grid d)) (level : ℝ) (n : Grid d) :=
  A.filter (h.good U level n)

def Certificate.low (w : Probe B) :=
  min (h.input (w.1.1-outer m w.2.2) w.1.2)
    (h.output (w.1.1+w.2.1.val-outer m w.2.2) (h.move w.2.1 w.1.2))

def Certificate.high (w : Probe B) :=
  max (h.input (w.1.1-outer m w.2.2) w.1.2)
    (h.output (w.1.1+w.2.1.val-outer m w.2.2) (h.move w.2.1 w.1.2))


end Blocks

end Label

end ComplexGap

end Directions.Critical
