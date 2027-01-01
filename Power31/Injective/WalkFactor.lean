/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkPhysical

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

theorem Ready.slope_eq (h : Ready L y) (hr : hue y 0 3 ≠ 0) {a b : ℝ}
    (he : ∀ i ∈ people (ground y) L, height y i = a*velocity (ground y) i+b) :
    a = rate y 0 / L := by
  obtain ⟨i,j,hij⟩ := h.active hr
  have hne := (system B).swap_ne hij
  have ht := h.crossing _ _ i.property j.property hne
  rw [h.known.single.timeOf_eq hij,he _ i.property,he _ j.property] at ht
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.known.injective.ne hne.symm))
  rw [slope] at ht
  linarith only [ht]

theorem Ready.factor (hs : (system B).Stationary μ) (h : Ready L y) (hl : Linear L y) :
    ∃ c : ℝ, ∀ i, measured ((move B).space.move i y) =
      c * signal L ((system B).space.move i (ground y)) := by
  obtain ⟨a,b,he⟩ := hl
  by_cases hr : hue y 0 3 = 0
  · exact ⟨0,fun i => by rw [measured_shift,h.report,hr,zero_mul,zero_mul,mul_zero]⟩
  have ha := h.slope_eq hr he
  refine ⟨hue y 0 2 * hue y 0 5 * hue y 0 3 *
    squash (b + rate y 0 * center L (ground y)),?_⟩
  intro i
  rw [measured_shift,(h.fixed i).1,(h.fixed i).2,h.report,Score.residue,
    signal_value hs L]
  by_cases hi : |velocity (ground y) i| < L
  · rw [ite_eq_left hi,he i hi,ha]
    have hh : rate y 0/L * velocity (ground y) i + b -
        rate y 0*(velocity (ground y) i/L - center L (ground y)) =
        b + rate y 0 * center L (ground y) := by ring
    rw [hh]
    ring
  rw [ite_eq_right hi]
  ring

theorem Ready.zero (hs : (system B).Stationary μ) (h : Ready L y) (hl : Linear L y) :
    Tendsto (fun n => (move B).space.avg measured n y) atTop (𝓝 0) := by
  obtain ⟨c,he⟩ := h.factor hs hl
  have ht := (tendsto_const_nhds (x:=c)).mul (show
    Tendsto (fun n => (system B).space.avg (signal L) n (ground y)) atTop (𝓝 0) from h.known.quiet)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [Axis.avg,he,←mul_sum]
  ring

theorem zero_mean [IsFiniteMeasure ν] (hs : (system B).Stationary μ)
    (h : (move B).Stationary ν) (hr : ∀ᵐ y ∂ν, Ready L y) :
    (∫ y, measured y ∂ν) = 0 := by
  have hm := (measured_cont (B:=B)).measurable
  have hh : ∃ C, ∀ y : Scene B, |measured y| ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image (measured_cont (B:=B)).abs).bddAbove
    exact ⟨C,fun y => hC (Set.mem_image_of_mem _ (Set.mem_univ y))⟩
  obtain ⟨C,hC⟩ := hh
  rw [←integral_upper_eq (h.space 1) hm hC]
  apply integral_eq_zero_of_ae
  filter_upwards [h.space.limit hm hC,hr,linear hs h hr] with y he hy hl
  exact tendsto_nhds_unique he (hy.zero hs hl)

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
