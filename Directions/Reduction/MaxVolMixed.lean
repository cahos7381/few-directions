module

public import Directions.Occupancy.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# An expansion by rows and its exact rank cutoff
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace MaxVol

open Matrix
open scoped Classical Matrix
variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
variable {A B C T : Matrix ι ι ℂ} {k : ℕ} {a b ε : ℝ}


def mix {R : Type*} (A B : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of (s.piecewise A.row B.row)

omit [Fintype ι] in
theorem mix_in {R : Type*} (A B : Matrix ι ι R) {s : Finset ι} {i : ι} (h : i ∈ s) :
    (mix A B s).row i = A.row i := by
  change s.piecewise A.row B.row i = _
  exact piecewise_eq_of_mem _ _ _ h

omit [Fintype ι] in
theorem mix_out {R : Type*} (A B : Matrix ι ι R) {s : Finset ι} {i : ι} (h : i ∉ s) :
    (mix A B s).row i = B.row i := by
  change s.piecewise A.row B.row i = _
  exact piecewise_eq_of_notMem _ _ _ h

omit [Fintype ι] in
theorem mix_zero {R : Type*} (A B : Matrix ι ι R) : mix A B ∅ = B := by
  ext i j
  exact congrFun (mix_out A B (notMem_empty i)) j

theorem expand {R : Type*} [CommRing R] (A B : Matrix ι ι R) :
    (A + B).det = ∑ s : Finset ι, (mix A B s).det :=
  detRowAlternating.map_add_univ A.row B.row

theorem linearly_free {s : Finset ι} (h : (mix A B s).det ≠ 0) :
    LinearIndependent ℂ (A.row ∘ ((↑) : ↥s → ι)) := by
  have he : A.row ∘ ((↑) : ↥s → ι) = (mix A B s).row ∘ ((↑) : ↥s → ι) :=
    funext fun i => (mix_in A B i.2).symm
  rw [he]
  exact (linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective

theorem row_count {s : Finset ι} (h : (mix A B s).det ≠ 0) : s.card ≤ A.rank := by
  have he := finrank_span_eq_card (linearly_free h)
  rw [Fintype.card_coe] at he
  rw [← he, ← finrank_span_range_row]
  exact Submodule.finrank_mono (Submodule.span_mono
    (Set.range_comp_subset_range ((↑) : ↥s → ι) A.row))

theorem vanish {s : Finset ι} (h : A.rank < s.card) (B : Matrix ι ι ℂ) :
    (mix A B s).det = 0 := by
  by_contra hh
  exact h.not_ge (row_count hh)

end MaxVol

end Directions
