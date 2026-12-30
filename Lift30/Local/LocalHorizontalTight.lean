/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalLogTight
public import Lift30.Local.LocalRestriction
public import Lift30.Local.LocalRecurrence
public import Lift30.Local.LocalAxisShift
public import Lift30.Local.LocalTraceTight

/-!
# Every stationary horizontal chart is tight in spatial rank
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Rank.Flow Ω} {P : Ω → Rank.Profile} {V : Ω → ℤ → E}

theorem LocalRowLaw.horizontal_tail (h : LocalRowLaw F μ P) (hv : LocalHorizontal F μ V) :
    ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖) := by
  let A := {ω | ¬ AxisTail (fun i => ‖V ω i‖)}
  have hm : MeasurableSet A := hv.measurable_tight.compl
  rw [ae_iff]
  by_contra hA
  let ρ := onEvent μ A
  have : IsProbabilityMeasure ρ := onEvent_probability hA
  have h' : LocalRowLaw F ρ P := h.restrict hm (fun t k =>
    (hv.shift_tight t k).mono fun _ hω => not_congr hω)
  have hv' := hv.ac (onEvent_ac μ A)
  apply additive_tight_exists h'.stationary.follow
    (hv'.measurable_mateLog h'.stationary) (hv'.mateLog_add 1) (h'.recurrence hv')
  filter_upwards [onEvent_mem μ hm,h'.horizontal_tight (V := V)] with ω hb ht
  exact fun he => hb (ht he)

end Directions.BandGap.Lift
