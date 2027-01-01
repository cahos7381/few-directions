/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! Finite alphabets and multiplicative Mahler measure at a complex parameter. -/

def mass (q : ℂ) : ℝ :=
  ((((minpoly ℤ q).map (algebraMap ℤ ℂ)).roots).map (fun z => max (1:ℝ) ‖z‖)).prod

def Lehmer : Prop :=
  ∃ b : ℝ, 1<b ∧ ∀ q : ℂ, 1<‖q‖ → IsIntegral ℤ q → b ≤ mass q

variable {q x : ℂ} {d m i j : ℕ}

def digits (m : ℕ) (q : ℂ) : ℕ → Finset ℂ
  | 0 => {0}
  | d+1 => (range m).biUnion fun i => (digits m q d).image (fun x => (i:ℂ)+q*x)

theorem digit_mem : x ∈ digits m q (d+1) ↔
    ∃ i<m, ∃ y∈digits m q d, (i:ℂ)+q*y=x := by
  simp only [digits,mem_biUnion,mem_range,mem_image]

theorem digit_zero (hm : 2≤m) (q : ℂ) (d : ℕ) : 0 ∈ digits m q d := by
  induction d with
  | zero => exact mem_singleton_self _
  | succ d ih => exact digit_mem.mpr ⟨0,by omega,_,ih,by simp⟩

end ComplexGap

end Directions.Critical
