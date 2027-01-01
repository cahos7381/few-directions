/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridInput
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

def Form.real (G : Form ℤ) : Form ℝ :=
  ⟨G.a,G.b,G.c,G.d,G.e,G.f⟩

def OnReal (F : Form ℝ) (S : Points) : Prop :=
  ∀ z ∈ S, F.val z.1 z.2 = 0

def IntegralModel : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ F : Form ℝ, F.disc ≠ 0 →
    ∀ S : Points, Inside N S → OnReal F S → 5 ≤ S.card →
      ∃ G : Form ℤ, G.bounded (N^16) ∧ G.primitive ∧ G.disc ≠ 0 ∧ Lies G S ∧
        ∃ c : ℝ, c ≠ 0 ∧ ∀ x y : ℝ, F.val x y = c * G.real.val x y

end Directions.Grid
