/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.BinTelescoping

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-- The endpoints move with the mark, not with the rank variable. -/
def testCost (l : ℕ) (ρ : ℝ) := 2/discount l + 8192/ρ

theorem testCost_pos (l : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < testCost l ρ :=
  add_pos (div_pos (by norm_num) (disc_pos _)) (div_pos (by norm_num) hρ)

namespace Side
variable {R : Side} {a n l b : ℕ} {x : ℂ} {ρ : ℝ} {u v : ℝ → ℝ} {f : ℕ → ℝ}

def Stable (S : Finset ℕ) (V : ℕ → ℝ) (u : ℝ → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, |u (V i)-u (V j)| ≤ 128*|V i-V j|

theorem moving_ramp (hf : Monotone f) (hρ : 0 < ρ) (hb : b ∈ range (2^l))
    (hw : ∀ i ∈ R.classOf a n l x b, ρ/4 ≤ v (R.v i) - u (R.v i))
    (hu : Stable (R.classOf a n l x b) R.v u) (hv : Stable (R.classOf a n l x b) R.v v) :
    |(∑ i ∈ R.classOf a n l x b, ramp (u (R.v i)) (v (R.v i)) (f i)) -
      ∑ i ∈ R.classOf a n l x b, sec (primitive f a n) (u (R.v i)) (v (R.v i))| ≤
        testCost l ρ * R.defect a n x := by
  let F := fun w k => ramp (u w) (v w) (f k)
  have hpos : ∀ i ∈ R.classOf a n l x b, u (R.v i) < v (R.v i) :=
    fun i hi => by linarith only [hρ,hw i hi]
  suffices hh : R.Test a n l x b F (testCost l ρ) by
    simp only [sec_mean,←sum_sub_distrib]
    exact hh.bound hb
  refine ⟨(testCost_pos l hρ).le,?_,?_⟩
  · intro i hi
    refine (ramp_signed hf a n (R.flag l x b) (hpos i hi)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (error_nonneg ..)
    rw [testCost,add_mul,div_mul_cancel₀ _ (disc_pos l).ne']
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (disc_pos _).le)
  intro m _ i hi j hj hh c
  have hu' := (hu i hi j hj).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hv' := (hv i hi j hj).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  let e := error (R.flag (m+1) x c) a n
  have he : 0 ≤ e := error_nonneg ..
  refine (ramp_change hf a n (R.flag (m+1) x c) (hpos i hi) (hpos j hj) hu' hv').trans ?_
  calc
    _ ≤ 8*e*(128*discount m)/(ρ/4) := by
      apply div_le_div_of_nonneg_left _ (by positivity) (hw i hi)
      exact mul_nonneg (mul_nonneg (by norm_num) he) (mul_nonneg (by norm_num) (disc_pos _).le)
    _ = (8192/ρ)*discount (m+1)*e := by rw [disc_step];ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ he
      apply mul_le_mul_of_nonneg_right _ (disc_pos _).le
      exact le_add_of_nonneg_left (div_nonneg (by norm_num) (disc_pos _).le)

end Side

end Directions.BandGap.Lift.Polar
