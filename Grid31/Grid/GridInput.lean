/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-- A homogeneous quadratic in projective coordinates, evaluated on the affine chart. -/
structure Form (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

namespace Form
variable {R : Type*} [CommRing R] (F : Form R)

def val (x y : R) : R :=
  F.a*x^2 + F.b*x*y + F.c*y^2 + F.d*x + F.e*y + F.f

def delta : R := F.b^2 - 4*F.a*F.c

def disc : R :=
  4*F.a*F.c*F.f + F.b*F.d*F.e - F.a*F.e^2 - F.c*F.d^2 - F.b^2*F.f

def bounded (G : Form ℤ) (H : ℕ) : Prop :=
  G.a.natAbs ≤ H ∧ G.b.natAbs ≤ H ∧ G.c.natAbs ≤ H ∧
  G.d.natAbs ≤ H ∧ G.e.natAbs ≤ H ∧ G.f.natAbs ≤ H

def primitive (G : Form ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ G.a → (p:ℤ) ∣ G.b → (p:ℤ) ∣ G.c →
    (p:ℤ) ∣ G.d → (p:ℤ) ∣ G.e → (p:ℤ) ∣ G.f → False

end Form

abbrev Points := Finset (ℤ × ℤ)

def Inside (N : ℕ) (S : Points) : Prop :=
  ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ (N:ℤ) ∧ 0 ≤ z.2 ∧ z.2 ≤ (N:ℤ)

def Lies (F : Form ℤ) (S : Points) : Prop :=
  ∀ z ∈ S, F.val z.1 z.2 = 0

def NonParabolic : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ F : Form ℤ, F.bounded (N^16) → F.disc ≠ 0 →
    F.delta ≠ 0 → ∀ S : Points, Inside N S → Lies F S → S.card ^ 3 ≤ N

def SmallDivisors : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n.divisors.card ^ k ≤ n

end Directions.Grid
