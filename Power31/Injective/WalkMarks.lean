/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkPass

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

variable {y : Scene B} {π : ProbabilityMeasure (Scene B)} {ν : Measure (Scene B)}
  {N : ℕ → ℕ} {d : ℕ → Tail.Window → Paint}

def expand (s : ℝ) := s/(1-|s|)

theorem expand_at {s : ℝ} (hs : |s| < 1) : ContinuousAt expand s :=
  continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt)
    (sub_pos.mpr hs).ne'

theorem expand_squash (s : ℝ) : expand (squash s) = s := by
  have hh : 0 < 1+|s| := by positivity
  rw [expand,squash,abs_div,abs_of_pos hh]
  have he : 1-|s|/(1+|s|) = (1+|s|)⁻¹ := by field_simp; ring
  rw [he,div_inv_eq_mul,div_mul_cancel₀ _ hh.ne']

def height (y : Scene B) (i : ℤ) := expand (hue y (0,i) 1)
def rate (y : Scene B) (t : ℤ) := hue y (t,0) 4 / hue y (t,0) 3
def slope (L : ℝ) (y : Scene B) (t : ℤ) := rate y t/L
def measured (y : Scene B) := hue y 0 2 * hue y 0 5 * hue y 0 6

theorem height_meas (i : ℤ) : Measurable (fun y : Scene B => height y i) :=
  (hue_cont (B:=B) _ 1).measurable.div
    (measurable_const.sub (continuous_abs.measurable.comp (hue_cont (B:=B) _ 1).measurable))

theorem slope_meas (L : ℝ) (t : ℤ) : Measurable (fun y : Scene B => slope L y t) :=
  ((hue_cont (B:=B) (t,0) 4).measurable.div (hue_cont (B:=B) (t,0) 3).measurable).div_const _

theorem measured_cont : Continuous (measured (B:=B)) :=
  ((hue_cont (B:=B) _ 2).mul (hue_cont (B:=B) _ 5)).mul (hue_cont (B:=B) _ 6)

theorem height_shift (y : Scene B) (t i : ℤ) :
    height ((move B).space.move t y) i = height y (t+i) := by
  change expand (hue (Paths.shift (0,t) y) (0,i) 1) = _
  rw [hue_shift,show ((0,t)+(0,i):Tail.Window) = (0,t+i) by ext <;> simp]
  rfl

theorem slope_shift (L : ℝ) (y : Scene B) (t j : ℤ) :
    slope L ((move B).root y t 0) j = slope L y (t+j) := by
  rw [Paths.root_eq,slope,slope,rate,rate,hue_shift,hue_shift,
    show ((t,0)+(j,0):Tail.Window) = (t+j,0) by ext <;> simp]

theorem measured_shift (y : Scene B) (i : ℤ) :
    measured ((move B).space.move i y) =
      hue y (0,i) 2 * hue y (0,i) 5 * hue y (0,i) 6 := by
  change measured (Paths.shift (0,i) y) = _
  rw [measured,hue_shift,hue_shift,hue_shift,add_zero]

def regular (y : Scene B) (w : Tail.Window) :=
  |hue y w 0| < 1 ∧ |hue y w 1| < 1

structure Ready (L : ℝ) (y : Scene B) : Prop extends TrueBase L y where
  crossing : ∀ i j, i ∈ people (ground y) L → j ∈ people (ground y) L → i ≠ j →
    height y j-height y i = slope L y ((system B).timeOf (ground y) i j) *
      (velocity (ground y) j-velocity (ground y) i)
  fixed : ∀ i, hue y (0,i) 2 = hue y 0 2 ∧ hue y (0,i) 5 = hue y 0 5
  active : hue y 0 3 ≠ 0 → (0:ℤ) ∈ labels (ground y) L
  report : ∀ i, hue y (0,i) 6 = hue y 0 3 *
    Score.residue (signal L ((system B).space.move i (ground y))) (height y i) (rate y 0)

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
