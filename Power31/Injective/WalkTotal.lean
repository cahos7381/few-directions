/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkFactor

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

def entry (u : Paint) := (u 2:ℝ) * (u 5:ℝ) * (u 6:ℝ)
def total (N : ℕ) (d : Tail.Window → Paint) :=
  ∑ j ∈ Tail.axis (5*N), ∑ i ∈ Tail.axis (5*N), entry (d (j,i))

theorem read_entry (x : State B) (L : ℝ) (d : Tail.Window → Paint) (j i : ℤ) :
    measured ((move B).root (decorate L x d) j i) = entry (d (j,i)) := by
  rw [measured,hue_root,hue_root,hue_root]
  rfl

theorem Trials.total_zero (hs : (system B).Stationary μ)
    (h : Trials x L N d π) (hN : Tendsto N atTop atTop)
    (hr : ∀ᵐ y ∂(π:Measure (Scene B)), Ready L y) :
    Tendsto (fun n => total (N n) (d n) / (N n:ℝ)^2) atTop (𝓝 0) := by
  let f : C(Scene B,ℝ) := ⟨measured,measured_cont⟩
  have hi : (∫ y, f y ∂((100:ENNReal) • (π:Measure (Scene B)))) = 0 := by
    rw [integral_smul_measure]
    exact (congrArg _ (zero_mean hs (Trials.stationary h hN) hr)).trans (smul_zero _)
  have ht := Square.Limit.scaled h hN f
  rw [hi] at ht
  apply ht.congr'
  filter_upwards with n
  unfold total
  congr 1
  apply sum_congr rfl
  intro j _
  rw [←Square.sum_uniform]
  exact sum_congr rfl (fun i _ => read_entry x L (d n) j _)

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
