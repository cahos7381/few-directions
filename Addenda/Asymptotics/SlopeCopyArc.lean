module

public import Addenda.Asymptotics.SlopeCopyTurns

/-!
# Reading the cyclic order after an arbitrary change of origin
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


theorem arc_shift (ha : a∈Set.Ico (0:ℝ) 1) (hb : b∈Set.Ico (0:ℝ) 1) :
    Int.fract (b-a)=if a≤b then b-a else b-a+1 := by
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨hb,hb'⟩ := hb
  split
  · exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  have he : ⌊b-a⌋=(-1:ℤ) := by rw [Int.floor_eq_iff];push_cast;constructor <;> linarith
  rw [Int.fract,he];push_cast;ring

theorem arc_mem (h : point b≠point a) : Int.fract (b-a)∈Set.Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg _) ?_,Int.fract_lt_one _⟩
  intro h0
  have he := point_fract (b-a)
  rw [←h0,point_zero,point_sub] at he
  exact h ((div_eq_one_iff_eq (unit_ne (point_unit a))).mp he.symm)

theorem arc_order {a' b' d' : ℝ} (ha : a∈Set.Ico (0:ℝ) 1)
    (hb : b∈Set.Ico (0:ℝ) 1) (hd : d∈Set.Ico (0:ℝ) 1)
    (ha' : a'∈Set.Ico (0:ℝ) 1) (hb' : b'∈Set.Ico (0:ℝ) 1) (hd' : d'∈Set.Ico (0:ℝ) 1)
    (h₁ : a≤b ↔ a'≤b') (h₂ : a≤d ↔ a'≤d') (h₃ : d≤b ↔ d'≤b') :
    Int.fract (b-a)<Int.fract (d-a) ↔ Int.fract (b'-a')<Int.fract (d'-a') := by
  simp only [arc_shift ha hb,arc_shift ha hd,arc_shift ha' hb',arc_shift ha' hd',←h₁,←h₂]
  have h₄ := hb.1
  have h₅ := hd.2
  have h₆ := hd.1
  have h₇ := hb.2
  have h₈ := hb'.1
  have h₉ := hd'.2
  have h₁₀ := hd'.1
  have h₁₁ := hb'.2
  split_ifs
  · simpa [←not_le] using h₃.not
  · exact iff_of_true (by linarith) (by linarith)
  · exact iff_of_false (by linarith) (by linarith)
  simpa [←not_le] using h₃.not

theorem height_arc (hb : point b≠point a) (hd : point d≠point a) :
    height (point a) (point b)<height (point a) (point d) ↔
    Int.fract (b-a)<Int.fract (d-a) := by
  rw [height,height,←point_sub,←point_sub,←point_fract (b-a),←point_fract (d-a),
    chart_point (arc_mem hb),chart_point (arc_mem hd)]
  rw [Real.strictMonoOn_tan.lt_iff_lt (rad_mem (arc_mem hb)) (rad_mem (arc_mem hd))]
  simp only [rad,sub_lt_sub_iff_right,mul_lt_mul_iff_right₀ Real.pi_pos]

end Turn.Copy

end Directions
