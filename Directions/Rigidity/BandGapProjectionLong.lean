module

public import Directions.Rigidity.BandGapProjectionCover

/-!
# A uniform bound in the ratio of long to short projection widths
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


theorem projection_slice_bound [IsFiniteMeasure μ] (hm : 0 ≤ M)
    (hs : ShortRows μ g A t M) (ht : 0 < t) (hx : x ≤ y) :
    μ.real (projectionSlice g A x y) ≤ ((y-x)/t+1)*M := by
  let n := ⌊(y-x)/t⌋₊
  have hu : y ≤ x+((n:ℝ)+1)*t := by
    have he := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((y-x)/t))
    dsimp [n]
    linarith
  have h₁ : projectionSlice g A x y ⊆ projectionSlice g A x (x+((n:ℝ)+1)*t) :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hu⟩
  refine ((measureReal_mono h₁).trans (projection_slice_count hm hs x n)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx) ht.le)) _) hm

theorem projection_long_bound [IsFiniteMeasure μ] (hm : 0 ≤ M)
    (hs : ShortRows μ g A (a*d/4) (17*M)) (ha : 0 < a) (hd : 0 < d)
    (hu : d ≤ D) (y : ℝ) :
    μ.real {p | p ∈ A ∧ |g p-y| ≤ a*D} ≤ 153*D/d*M := by
  have hD := hd.trans_le hu
  have h₁ : {p | p ∈ A ∧ |g p-y| ≤ a*D} ⊆ projectionSlice g A (y-a*D) (y+a*D) := by
    rintro p ⟨hp,hx⟩
    rw [abs_le] at hx
    exact ⟨hp,by linarith,by linarith⟩
  refine ((measureReal_mono h₁).trans
    (projection_slice_bound (by positivity) hs (by positivity) (by nlinarith))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hm
  field_simp
  linarith [mul_le_mul_of_nonneg_left hu ha.le]

end BandGap

end Directions
