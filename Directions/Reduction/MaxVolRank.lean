module

public import Directions.Reduction.MaxVolStability

/-!
# Row and column deletion change rank by at most their total size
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


omit [DecidableEq ι] in
theorem rank_plus (U V : Matrix ι κ ℂ) :
    (U + V).rank ≤ U.rank + V.rank := by
  let W (U : Matrix ι κ ℂ) := Submodule.span ℂ (Set.range U.row)
  have hl : W (U + V) ≤ W U ⊔ W V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [row_add]
    exact Submodule.mem_sup.mpr ⟨U.row i, Submodule.subset_span (Set.mem_range_self i),
      V.row i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  rw [← finrank_span_range_row, ← finrank_span_range_row U, ← finrank_span_range_row V]
  exact (Submodule.finrank_mono hl).trans
    (Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq (W U) (W V)))

omit [DecidableEq ι] in
theorem rank_rows (U : Matrix ι κ ℂ) (s : Finset ι) (h : ∀ i ∉ s, ∀ j, U i j = 0) :
    U.rank ≤ s.card := by
  have hs : Submodule.span ℂ (Set.range U.row) ≤
      Submodule.span ℂ (Set.range (U.row ∘ ((↑) : ↥s → ι))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.subset_span (Set.mem_range_self (⟨i, hi⟩ : ↥s))
    · have hu : U.row i = 0 := funext (h i hi)
      rw [hu]
      exact Submodule.zero_mem _
  rw [← finrank_span_range_row]
  apply (Submodule.finrank_mono hs).trans
  let f := U.row ∘ ((↑) : ↥s → ι)
  apply (finrank_span_le_card (R := ℂ) (Set.range f)).trans
  simpa only [Set.toFinset_card, Fintype.card_coe] using Fintype.card_range_le f

omit [DecidableEq ι] in
theorem cross_rank (U : Matrix ι κ ℂ) (s : Finset ι) (t : Finset κ)
    (h : ∀ i ∉ s, ∀ j ∉ t, U i j = 0) : U.rank ≤ s.card + t.card := by
  classical
  let V := Matrix.of fun i j => if i ∈ s then U i j else 0
  let W := Matrix.of fun i j => if i ∈ s then 0 else U i j
  have he : U = V + W := by
    ext i j
    by_cases hi : i ∈ s <;> simp [V, W, hi]
  have hp : V.rank ≤ s.card := rank_rows V s fun i hi j => by simp [V, hi]
  have hn : W.rank ≤ t.card := by
    rw [← rank_transpose]
    apply rank_rows _ t
    intro j hj i
    by_cases hi : i ∈ s
    · simp [W, hi]
    · simp [W, hi, h i hi j hj]
  rw [he]
  exact (rank_plus V W).trans (Nat.add_le_add hp hn)

end MaxVol

end Directions
