/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGBase
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

namespace Words

/-! Finite words used by the one-dimensional packing argument. -/

variable {q x : ℝ} {d m : ℕ}

def words (q : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | d+1 => ((words q d).image (fun x => q*x)) ∪
           ((words q d).image (fun x => 1+q*x))

theorem mem_next : x ∈ words q (d+1) ↔
    ∃ y∈words q d, x=q*y ∨ x=1+q*y := by
  rw [words,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact ⟨y,hy,Or.inl rfl⟩
    exact ⟨y,hy,Or.inr rfl⟩
  rintro ⟨y,hy,rfl|rfl⟩
  · exact Or.inl ⟨_,hy,rfl⟩
  exact Or.inr ⟨_,hy,rfl⟩

def digits (m : ℕ) (q : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | d+1 => (range m).biUnion fun i => (digits m q d).image (fun x => (i:ℝ)+q*x)

theorem digit_mem : x ∈ digits m q (d+1) ↔
    ∃ i<m, ∃ y∈digits m q d, (i:ℝ)+q*y=x := by
  simp only [digits,mem_biUnion,mem_range,mem_image]

theorem digit_zero (hm : 2≤m) (q : ℝ) (d : ℕ) : 0 ∈ digits m q d := by
  induction d with
  | zero => exact mem_singleton_self _
  | succ d ih => exact digit_mem.mpr ⟨0,by omega,_,ih,by simp⟩

end Words

end Boundary

namespace MeasureGrowth

def value (A : Finset ℝ) (i : ℕ) : ℝ :=
  if hi : i<A.card then A.orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem value_mem {A : Finset ℝ} {i : ℕ} (hi : i<A.card) : value A i ∈ A := by
  rw [value,dite_eq_left hi]
  exact A.orderEmbOfFin_mem _ _

theorem value_lt {A : Finset ℝ} {i j : ℕ} (h : i<j) (hj : j<A.card) :
    value A i < value A j := by
  rw [value,dite_eq_left (h.trans hj),value,dite_eq_left hj]
  exact (A.orderEmbOfFin rfl).strictMono h

end MeasureGrowth

end Directions.Critical
