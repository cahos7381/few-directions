module

public import Directions.Rigidity.BandGapOuterLimit

/-!
# Long projection intervals covered by short windows centered at contributing points
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ : Measure ℂ} {γ β : Measure ℝ}
variable {A K : Set ℂ} {G : Set ℝ} {p q z : ℂ}
variable {g : ℂ → ℝ} {v w r s t u c d D ε a B M e x y : ℝ}


def projectionSlice (g : ℂ → ℝ) (A : Set ℂ) (x y : ℝ) :=
  {p | p ∈ A ∧ x ≤ g p ∧ g p ≤ y}

def ShortRows (μ : Measure ℂ) (g : ℂ → ℝ) (A : Set ℂ) (t M : ℝ) :=
  ∀ p ∈ A, μ.real {z | |g z - g p| ≤ t} ≤ M

theorem projection_slice_short [IsFiniteMeasure μ]
    (hm : 0 ≤ M) (hs : ShortRows μ g A t M) (h : y ≤ x+t) :
    μ.real (projectionSlice g A x y) ≤ M := by
  by_cases hn : (projectionSlice g A x y).Nonempty
  · obtain ⟨p,hp,h₁,h₂⟩ := hn
    refine (measureReal_mono ?_).trans (hs p hp)
    rintro z ⟨_,hz,hz'⟩
    change |g z-g p| ≤ t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rwa [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]

theorem projection_slice_count [IsFiniteMeasure μ] (hm : 0 ≤ M)
    (hs : ShortRows μ g A t M) (x : ℝ) (n : ℕ) :
    μ.real (projectionSlice g A x (x+((n:ℝ)+1)*t)) ≤ ((n:ℝ)+1)*M := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul]
      exact projection_slice_short hm hs le_rfl
  | succ n ih =>
      let z := x+((n:ℝ)+1)*t
      let y := x+(((n+1:ℕ):ℝ)+1)*t
      have h : y ≤ z+t := by dsimp [y,z]; push_cast; linarith
      have hu : projectionSlice g A x y ⊆ projectionSlice g A x z ∪ projectionSlice g A z y := by
        rintro p ⟨hp,hp₁,hp₂⟩
        rcases le_total (g p) z with he|he
        · exact Or.inl ⟨hp,hp₁,he⟩
        exact Or.inr ⟨hp,he,hp₂⟩
      refine ((measureReal_mono hu).trans (measureReal_union_le _ _)).trans ?_
      refine (add_le_add ih (projection_slice_short hm hs h)).trans ?_
      push_cast
      linarith

end BandGap

end Directions
