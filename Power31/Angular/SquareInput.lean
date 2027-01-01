/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.Quantile

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Finite distortion estimates on blocks of dyadic rank levels
-/

/-- Chord deviation on the ninefold enlargement of cell i at width v. -/
def nine (f : ℕ → ℝ) (v i : ℕ) : ℝ :=
  flat f ((i-4)*v) (9*v)

/-- Chord slope of the ordinary cell i at width v. -/
def chord (f : ℕ → ℝ) (v i : ℕ) : ℝ :=
  (f ((i+1)*v)-f (i*v)) / (v:ℝ)

/-- Cost at one rank level, with p indexed by cell and then width. -/
def fee (M b : ℕ) (p : ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ slots M 1 (2^r*b), ((2^r*b:ℕ):ℝ) * p i (2^r*b)

/-- A local recursion from a coarser ancestor and a smaller cell in
the ninefold enlargement. -/
def Improves (M b l k B : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ → ℝ) :=
  ∀ w i : ℕ, let u := 2^k*w; let v := 2^l*u
    b ≤ w → B ≤ i → (i+B+1)*v ≤ M →
    (G ∩ bar ((i-4)*v) (9*v)).Nonempty →
    ∀ j ∈ bar (i*2^l) (2^l), ∃ z ∈ bar ((j-4)*2^k) (9*2^k),
      nine f u j ^ 2 ≤ (1/100:ℝ)*nine f v i ^ 2 +
        1/(1000*(2^k:ℝ))*nine f w z ^ 2 + p i v

/-- One rank passes every check, including at both extreme levels. -/
def SafePath (M b r s : ℕ) (f : ℕ → ℝ) (x : ℕ) : Prop :=
  ∀ t ∈ Icc r s, let v := 2^t*b; let i := x/v; let V := 2^s*b
    4 ≤ i ∧ (i+5)*v ≤ M ∧ nine f v i < 1/100 ∧ 0 < chord f v i ∧
    chord f V (x/V) ≤ 2*chord f v i ∧ chord f v i ≤ 2*chord f V (x/V)

/-- The accumulated cost bounds failures on every consecutive block. -/
structure Ledger (M b d : ℕ) (G : Finset ℕ) (f : ℕ → ℝ) (c : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ c t
  good : ∀ r s, r ≤ s → s < d → ∃ E ⊆ G,
    (((G \ E).card:ℝ) ≤ 12*((2^s*b:ℕ):ℝ) + ∑ t ∈ Icc r s, c t) ∧
    ∀ x ∈ E, SafePath M b r s f x

/-- Uniform bound needed to select a common block across many products. -/
def Gains (l k B : ℕ) (C : ℝ) :=
  ∀ {M b d : ℕ} {G : Finset ℕ} {f : ℕ → ℝ} {p : ℕ → ℕ → ℝ},
    0 < b → G ⊆ range M → Monotone f → (∀ i v, 0 ≤ p i v) →
    Improves M b l k B G f p → ∃ c, Ledger M b d G f c ∧
      (∑ t ∈ range d, c t) ≤ C * ((M:ℝ) + ∑ t ∈ range d, fee M b p t)

end Directions.BandGap.Lift.Polar
