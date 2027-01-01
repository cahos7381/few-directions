/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Real.GapReduction

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Boundary

/-! Uniform and three-exception versions of the logarithmic gap. -/

open MeasureGrowth

def LogCost (k r : ℕ) : ℝ := 1 + Real.log (1+(k:ℝ)/r)

theorem cost_one (k r : ℕ) : 1 ≤ LogCost k r :=
  le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

/-- The distinguished line is allowed to be any determined line. -/
def LogGap : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℂ) (x y : ℂ), ¬Collinear ℝ (P : Set ℂ) →
    x∈P → y∈P → x≠y → ¬Pattern P x y →
    let k := (sectionLine P x y).card
    let r := P.card-k
    let e := (lines P).card-k-1
    (k:ℝ) ≤ C * e * LogCost k r

/-- A single family of tests with three off-line points and a marked unit segment. -/
def ThreeOffGap : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℂ) (k : ℕ), ¬Collinear ℝ (P : Set ℂ) →
    (0:ℂ)∈P → (1:ℂ)∈P → ¬Pattern P 0 1 → (sectionLine P 0 1).card=k → P.card=k+3 →
    (k:ℝ) ≤ C * ((lines P).card-k-1:ℕ) * (1+Real.log (1+k:ℝ))

theorem specialize_gap (h : LogGap) : ThreeOffGap := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun P k hp hx hy hn hk hr => ?_⟩
  have hi := h P 0 1 hp hx hy zero_ne_one hn
  dsimp only at hi
  rw [hk,hr,Nat.add_sub_cancel_left] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold LogCost
  exact add_le_add_right (Real.log_le_log (by positivity) (by push_cast; linarith)) _

def logConstant (a : ℝ) := 10*((Real.log 6+Real.log a+1)/Real.log a)

theorem logConstant_pos {a : ℝ} (ha : 1<a) : 0<logConstant a := by
  have h := Real.log_pos ha
  have h' := Real.log_pos (by norm_num : (1:ℝ) < 6)
  unfold logConstant
  positivity

theorem estimate_length {a : ℝ} (ha : 1<a) {d k r : ℕ} (hr : 0<r)
    (h : a^d * r ≤ 6*(k:ℝ)+2*r) :
    10 * ((d:ℝ)+1) ≤ logConstant a * LogCost k r := by
  have h₀ := Real.log_pos ha
  have h₁ : 0<a := by linarith
  have h₂ : 0<(r:ℝ) := by positivity
  have h₃ : 0≤Real.log (1+(k:ℝ)/r) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₄ := Real.log_pos (by norm_num : (1:ℝ)<6)
  have he : a^d ≤ 6*(1+(k:ℝ)/r) := by
    field_simp
    linarith
  have hi := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hi
  unfold logConstant LogCost
  generalize Real.log (1+(k:ℝ)/r) = L at hi h₃ ⊢
  field_simp
  nlinarith [mul_nonneg h₃ (add_nonneg h₄.le h₀.le)]

end Boundary

end Directions.Critical
