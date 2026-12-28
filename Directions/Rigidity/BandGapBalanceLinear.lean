module

public import Directions.Rigidity.BandGapBalanceDense

/-!
# A monotone scaling law is linear in logarithmic coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

theorem floor_error (hm : PositiveNear m) (hmono : Monotone m)
    (hx : Scale m x a) (hy : Scale m y b) (hp : 0 < x)
    (hβ : 0 ≤ β) (he : β*x = a) (n : ℕ) :
    (n:ℝ) * |b - β*y| ≤ a := by
  let k : ℤ := ⌊(n:ℝ)*y/x⌋
  have hl : (k:ℝ)*x ≤ (n:ℝ)*y :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : (n:ℝ)*y ≤ ((k:ℝ)+1)*x :=
    ((div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)).le
  have hn : Scale m ((n:ℝ)*y) ((n:ℝ)*b) := by
    simpa using scale_multiple hm hy (n:ℤ)
  have h₁ := scale_mono hm hmono (scale_multiple hm hx k) hn hl
  have h₂ : (n:ℝ)*b ≤ ((k:ℝ)+1)*a := scale_mono hm hmono hn
    (by simpa using scale_multiple hm hx (k+1)) hu
  have h₃ := mul_le_mul_of_nonneg_left hl hβ
  have h₄ := mul_le_mul_of_nonneg_left hu hβ
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n), ← abs_mul]
  rw [abs_le]
  constructor <;> linarith [congrArg (fun z => (k:ℝ)*z) he]

theorem scale_linear (hm : PositiveNear m) (hmono : Monotone m)
    (hx : Scale m x a) (hy : Scale m y b) (hp : 0 < x)
    (hβ : 0 ≤ β) (he : β*x = a) : b = β*y := by
  by_contra h
  have hd := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (a / |b-β*y|)
  exact (floor_error hm hmono hx hy hp hβ he n).not_gt ((div_lt_iff₀ hd).mp hn)

end BandGap

end Directions
