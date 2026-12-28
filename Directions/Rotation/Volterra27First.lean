module

public import Directions.Rotation.Volterra27Outer

/-!
# First moments and same-side energies in reversed rank coordinates
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g : ℝ → ℝ} {m x y : ℝ}

theorem pos_first (hf : Monotone f) (hx : 0 ≤ x) : first (posTail f x) = total f x / 2 := by
  have h := law_first (portion_law hf.measurable _) (sub_le_self (1:ℝ) hx)
  unfold total
  linarith only [h]

theorem neg_first (hg : Monotone g) (hy : 0 ≤ y) : first (negTail g y) = -total g y / 2 := by
  have h := law_first (portion_law (f := fun u => -g u) hg.measurable.neg _)
    (sub_le_self (1:ℝ) hy)
  rw [intervalIntegral.integral_neg] at h
  unfold total
  linarith only [h]

theorem first_sum {p n : Measure ℝ} [IsFiniteMeasure p] [IsFiniteMeasure n]
    (hp : Bounded p) (hn : Bounded n) : first (p+n) = first p + first n :=
  integral_add_measure (Slab.moment_integrable hp) (Slab.moment_integrable hn)

theorem Shape.first_zero (h : Shape f g) : first (slice f g) = 0 := by
  have hp : Bounded (upper f 0) := by
    simpa only [posTail,sub_self] using h.pos_box ⟨zero_le_one, le_rfl⟩
  have hn : Bounded (lower g 0) := by
    simpa only [negTail,sub_self] using h.neg_box ⟨zero_le_one, le_rfl⟩
  have h₁ := pos_first h.mono zero_le_one
  have h₂ := neg_first h.mono' zero_le_one
  simp only [posTail,negTail,sub_self,total] at h₁ h₂
  rw [slice,first_sum hn hp,h₁,h₂,h.equal]
  ring

theorem Shape.middle_first (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1) :
    first (middle f g m) = (total g m - total f m)/2 := by
  have hf := h.first_zero
  rw [h.decompose hm,first_sum (bounded_sum (h.pos_box hm) (h.neg_box hm)) (h.middle_box hm),
    first_sum (h.pos_box hm) (h.neg_box hm),pos_first h.mono hm.1,neg_first h.mono' hm.1] at hf
  linarith only [hf]

theorem same_side_integral (hf : Monotone f) (x : ℝ) :
    (∫ u in (1-x)..1, (2*u-1-(1-x))*f u) = x * total f x - 2 * moment f x := by
  unfold total moment
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable.const_mul _)
    ((moment_integrable hf _ _).const_mul _)]
  apply intervalIntegral.integral_congr
  intro u _
  ring

theorem Shape.pos_energy (h : Shape f g) (hx : x ∈ Icc (0:ℝ) 1) :
    energy (posTail f x) (posTail f x) = x/2*total f x - moment f x := by
  have h₁ := law_positive (h.pos_box hx) (portion_law h.mono.measurable _) h.mono
    (sub_le_self _ hx.1)
  rw [same_side_integral h.mono] at h₁
  linarith only [h₁]

theorem Shape.neg_energy (h : Shape f g) (hy : y ∈ Icc (0:ℝ) 1) :
    energy (negTail g y) (negTail g y) = y/2*total g y - moment g y := by
  have h₁ := law_negative (h.neg_box hy) (portion_law (f := fun u => -g u)
    h.mono'.measurable.neg _) h.mono' (sub_le_self _ hy.1)
  rw [same_side_integral h.mono'] at h₁
  linarith only [h₁]

theorem Shape.same_energy (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1) :
    (energy (posTail f m) (posTail f m) + energy (negTail g m) (negTail g m))/2 =
    m/2 * total (average f g) m - moment (average f g) m := by
  rw [h.pos_energy hm, h.neg_energy hm, total_average h.mono h.mono',
    moment_average h.mono h.mono']
  ring

end Directions.Volterra
