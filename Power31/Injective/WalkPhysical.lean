/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkMarks
public import Power31.Injective.BandStraight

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

open _root_.Directions.BandGap.Lift.Incidence

abbrev g (y : Scene B) := (system B).timeOf (ground y)
abbrev place (y : Scene B) := position (ground y)
abbrev v (y : Scene B) := velocity (ground y)
abbrev dial (y : Scene B) := time (ground y)

theorem scene_physical (hs : (system B).Stationary μ) (h : (move B).Stationary ν)
    (hr : ∀ᵐ y ∂ν, TrueBase L y) : Rich.PhysicalLaw ν g := by
  have hg (i j : ℤ) : Measurable (fun y : Scene B => g y i j) :=
    (hs.measurable_timeOf i j).comp (ground_cont (B:=B)).measurable
  have hc : ∀ᵐ y ∂ν, Rich.common (g y) = (system B).together (ground y) :=
    hr.mono (fun _ hy => hy.known.single.common_time hy.known.complete)
  constructor
  · intro i j k
    simp only [Rich.common,Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (hg i j) (hg i k)))
  · intro a
    refine ⟨_,h.root 0 a,?_⟩
    filter_upwards [hc,(h.root 0 a).quasiMeasurePreserving.ae hc] with y h₁ h₂
    intro i j k
    rw [h₁,h₂,ground_root]
    have he := (system B).together_root (ground y) 0 a (a+i) (a+j) (a+k)
    simpa only [Flow.renumber,(system B).initial,add_sub_cancel_left] using he
  · exact hr.mono fun _ hy => hy.known.classes
  exact hr.mono fun _ hy => hy.known.read

theorem scene_clock (h : (move B).Stationary ν) (hr : ∀ᵐ y ∂ν, TrueBase L y) :
    ClockLaw ν dial (slope L) := by
  refine ⟨fun j => (time_measurable j).comp (ground_cont (B:=B)).measurable,
    slope_meas L,hr.mono fun _ hy => hy.known.time_growth,?_⟩
  intro a
  refine ⟨_,h.root a 0,?_⟩
  filter_upwards [hr,(h.root a 0).quasiMeasurePreserving.ae hr] with y hy hy' j
  exact ⟨hy.known.time_root (t:=a) (a:=0) hy'.known.toNormal j,slope_shift L y a j⟩

def Linear (L : ℝ) (y : Scene B) :=
  ∃ a b : ℝ, ∀ i ∈ people (ground y) L, height y i = a*velocity (ground y) i+b

theorem linear [IsFiniteMeasure ν] (hs : (system B).Stationary μ)
    (h : (move B).Stationary ν) (hr : ∀ᵐ y ∂ν, Ready L y) :
    ∀ᵐ y ∂ν, Linear L y := by
  let U : Set Incidence.Point := {p | |p.1| < L}
  have ho : IsOpen U := isOpen_lt continuous_fst.abs continuous_const
  have ht := hr.mono (fun _ hy => hy.toTrueBase)
  apply Rich.Bands.stationary_on_patch (u:=place) (v:=v) (z:=height) ho
    (scene_physical hs h ht) (hr.mono fun _ hy => hy.known.injective)
    (hr.mono fun _ hy => hy.known.position_growth) _ _ (scene_clock h ht)
  · intro i
    exact ((velocity_measurable hs i).comp (ground_cont (B:=B)).measurable).prodMk
      (height_meas _)
  · intro a
    refine ⟨_,h.space a,Eventually.of_forall fun y i => ?_⟩
    rw [marks,marks,v,v,ground_space,velocity_space,height_shift,add_comm i]
  · filter_upwards [hr] with y hy i j _
    have he := hy.known.meet i j
    unfold g place v dial
    linarith only [he]
  filter_upwards [hr] with y hy
  exact hy.crossing

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
