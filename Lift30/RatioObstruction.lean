/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RatioPlaces

/-!
# No stationary rows with a rigid clock and the local limit alternatives
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Tail

open Directions.LatticeGap MeasureTheory
open _root_.Lift30 (ratioField ClockCover ClockRigidity)

variable {K : Type} [Field K] [NumberField K]

def FiniteAlternatives (Q : ℤ → K × K) : Prop :=
  ∀ p : Place K, (∃ b : NNReal, ∃ hb : 1 < b, ∃ μ : ProbabilityMeasure (ℝ × ℝ),
    Tendsto (rankLaw (fun i => (p.adicAbv hb (Q i).1,p.adicAbv hb (Q i).2))) atTop (nhds μ)) ∨
  ∃ (E : Type) (_ : MetricSpace E) (_ : MeasurableSpace E) (_ : ProperSpace E) (_ : MeasurableEq E)
    (μ : Measure (ℝ × E)) (_ : IsProbabilityMeasure μ),
    (∀ x y z : E, dist x z ≤ max (dist x y) (dist y z)) ∧ ScaleLaw μ

theorem FiniteAlternatives.limits {Q : ℤ → K × K} (h : FiniteAlternatives Q) :
    FiniteLimits Q := by
  intro p
  rcases h p with ht | ⟨E,m,ms,pr,me,μ,hp,hE,hs⟩
  · exact ht
  exact False.elim (impossible_ultra hs hE)

/-- The analytic hypotheses at the finite and infinite places. They are only
needed on charts of the minimal field of cross-ratios. -/
def LocalLimits (g : Grid ℤ) (v u τ : ℤ → ℝ) : Prop :=
  ∀ [NumberField (ratioField (time g τ))],
    ∀ (Q : ℤ → ratioField (time g τ) × ratioField (time g τ))
      (C : Chart) (b : ℂ) (x y : Active g → ratioField (time g τ)),
      Represents (ratioField (time g τ)).val Q v u C b →
      Axis g Q x y →
      FiniteAlternatives Q ∧ ArchAlternatives g v x y Q (ratioField (time g τ)).val

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {g : Ω → Grid ℤ} {v u : Ω → ℤ → ℝ}

theorem Process.obstruction (h : Process μ g v u) :
    ∀ᵐ ω ∂μ, ∀ (τ : ℤ → ℝ) (D : Set ℝ) (M : ℝ),
      RankInput (g ω) (v ω) (u ω) τ →
      ClockCover (v ω) (u ω) D M →
      ClockRigidity (v ω) (time (g ω) τ) (meets (g ω)) →
      LocalLimits (g ω) (v ω) (u ω) τ → False := by
  filter_upwards [h.exclude_all] with ω he τ D M hi hc hr hl
  let L := ratioField (time (g ω) τ)
  let : NumberField L := hi.number_field hc hr
  obtain ⟨Q,C,b,hq⟩ := hi.represent
  obtain ⟨x,y,hxy⟩ := axis_exists (g ω) Q
  obtain ⟨hf,ha⟩ := hl Q C b x y hq hxy
  exact he L τ Q C b hi hq hf.limits
    (hi.arch hr hq hxy (generates (hq.projective hi hxy)) ha)

theorem no_process [IsProbabilityMeasure μ] {τ : Ω → ℤ → ℝ}
    (h : Process μ g v u)
    (hi : ∀ᵐ ω ∂μ, RankInput (g ω) (v ω) (u ω) (τ ω))
    (hc : ∀ᵐ ω ∂μ, ∃ D M, ClockCover (v ω) (u ω) D M)
    (hr : ∀ᵐ ω ∂μ, ClockRigidity (v ω) (time (g ω) (τ ω)) (meets (g ω)))
    (hl : ∀ᵐ ω ∂μ, LocalLimits (g ω) (v ω) (u ω) (τ ω)) : False := by
  obtain ⟨ω,he,hi,⟨D,M,hc⟩,hr,hl⟩ := (h.obstruction.and (hi.and (hc.and (hr.and hl)))).exists
  exact he _ D M hi hc hr hl

end Directions.BandGap.Lift.Tail
