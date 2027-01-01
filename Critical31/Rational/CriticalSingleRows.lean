/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalSinglePair

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Reduction to the five symbolic rows beginning with a descending step. -/

namespace IndexedSpokes

variable {C : IndexedSpokes} {i : ℤ} {a b c d r t u v k : ℝ}

namespace SingleContext

variable (H : C.SingleContext)
include H

theorem b_rows (S : C.SymbolicWindows) (R : C.RationalWindows) (hk : 1 < k)
    (h : C.BA i k c) : (k=4 ∨ k=3) ∧ c=4 := by
  have hp := sub_pos.mpr hk
  have hk' : 1+(k-1)=k := by ring
  obtain ⟨hu,hv⟩ := H.b_pair hk h.1 h.2
  rcases hv with he|he|he|he|he
  · have h₂ : c = 2 := by apply mul_left_cancel₀ (zero_lt_one.trans hk).ne';linarith
    exact (S.row0 i _ hp (by rw [hk',←h₂];exact h)).elim
  · have hm := S.row1 i _ hp (by rw [hk'];rwa [he] at h)
    exact ⟨Or.inl (by linarith),by linarith⟩
  · have h₂ : c = 2*(k-1) := by linarith
    have hm := S.row2 i _ hp (by rw [hk',←h₂];exact h)
    exact ⟨Or.inr (by linarith),by linarith⟩
  · have h₂ : k = 2 := by linarith
    subst k
    have hc : 0 < c-2 := by linarith
    rcases S.row3 i _ hc (by rw [show 2+(c-2)=c by ring];exact h) with ho|ho
    · exact (R.ba24 i (by rw [show (4:ℝ)=c by linarith];exact h)).elim
    exact (R.ba26 i (by rw [show (6:ℝ)=c by linarith];exact h)).elim
  have h₂ : c = 2/(k-1) := by rw [eq_div_iff hp.ne'];linarith
  exact (S.row4 i _ hp (by rw [hk',←h₂];exact h)).elim

theorem b_ba (S : C.SymbolicWindows) (R : C.RationalWindows) (hk : 1 < k)
    (h : C.Rec i (1-1/k) (1/k)) : (k=4 ∨ k=3) ∧ C.BA i k 4 := by
  obtain ⟨c,_,hh⟩ := H.b_next hk h
  obtain ⟨hk',rfl⟩ := H.b_rows S R hk hh
  exact ⟨hk',hh⟩

end SingleContext

end IndexedSpokes

end Directions.Critical
