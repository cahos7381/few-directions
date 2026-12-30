/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.Spectrum

/-!
# The finite minimum with the totient formula written out
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop


open Arithmetic Arithmetic.Stair Literal

/-- One size threshold, independent of the budget and the number of layers. -/
theorem finite_minimum :
    ∃ N : ℕ, ∀ n M : ℕ, N ≤ n → n ≤ M → M + 7 ≤ 2*n →
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget ConvexCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget EllipseCount n M d} (degree n M) ∧
      IsLeast {v : ℕ | ∃ j h : ℕ, 0 < j ∧ 0 < h ∧ n ≤ j*h ∧
        (2*j-1)*h ≤ M ∧ v = h.totient} (2*degree n M) := by
  obtain ⟨N,hN⟩ := seven.minimum
  refine ⟨N,?_⟩
  intro n M hn hM hb
  obtain ⟨hf,hw,hv,he,h,⟨j,hj,h₁,h₂⟩,hd,hmin⟩ := hN n M hn hM hb
  have hh : 0 < h := by
    by_contra! h'
    have hz : h = 0 := by omega
    rw [hz,mul_zero] at h₁
    omega
  refine ⟨hf,hw,hv,he,⟨j,h,hj,hh,h₁,h₂,hd⟩,?_⟩
  rintro v ⟨i,t,hi,-,hi₁,hi₂,rfl⟩
  exact hd.trans_le (hmin t ⟨i,hi,hi₁,hi₂⟩)

end Directions.BandGap.Lift.Drop
