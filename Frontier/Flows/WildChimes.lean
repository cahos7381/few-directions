/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildPrincipal
public import Frontier.Flows.WildTypical
public import Frontier.Flows.WildLocal
public import Lift30.Ranks.RecoverMaximum

/-!
# Unbounded returns to principal gaps and finitely many simultaneous contacts
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
variable {d : Matrix} {v τ : ℤ → ℝ}

def SparseHits (d : Matrix) (v τ : ℤ → ℝ) : Prop :=
  ∀ k a, {i | v i ≠ v k ∧ τ (d.hit i k) = τ a}.Finite

theorem Local.sparse (hl : Local d v) (hτ : ∀ a, {j | τ j = τ a}.Finite) :
    SparseHits d v τ := by
  intro k a
  refine ((hτ a).biUnion fun j _ => hl k j).subset ?_
  rintro i ⟨hi,he⟩
  exact Set.mem_biUnion he (show i ∈ {i | v i ≠ v k ∧ d.hit i k = d.hit i k} from ⟨hi,rfl⟩)

def Ringing (τ : ℤ → ℝ) : Prop := ∃ᶠ j : ℕ in atTop, τ j < τ (j+1)

namespace Drawing
open Wild.Paths Projection.Raw
variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.peak_events (e : Weak h φ ν) :
    Rank.Stationary (ν : Measure (State B)) (fun i => {x | Peak (clockData x) i}) := by
  have hm : MeasurableRatios (clockData (B := B)) := fun i k => (continuous_clock i k).measurable
  refine ⟨hm.peak,?_⟩
  intro j
  refine ⟨_,e.stationary.time j,?_⟩
  have hl : Large P (fun _ _ _ => True) := by intro L q; simp
  filter_upwards [e.select hl] with x hh i
  obtain ⟨p,w,hw,_⟩ := hh
  have hr := hw.rotated j 0
  rw [Flow.root,(system B).space.zero] at hr
  refine ⟨fun hp l => ?_,fun hp => hr.peak hp⟩
  rw [hr]
  exact hp _

theorem Weak.peaks (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), (∃ i, Peak (clockData x) i) → Recover.Peaks (clockData x) := by
  have hp := e.peak_events
  filter_upwards [hp.unbounded,hp.reflect.unbounded] with x h₁ h₂ he
  refine ⟨he,h₁ he,h₂ ?_⟩
  obtain ⟨i,hi⟩ := he
  exact ⟨-i,by simpa only [neg_neg,Set.mem_ofPred] using hi⟩

theorem sounding {x : State B} {t : Clock} (hp : Recover.Peaks (clockData x))
    (ht : Observes (clockData x) t) : Ringing (watch x) := by
  apply frequently_atTop.mpr
  intro n
  obtain ⟨j,hj,he⟩ := frequently_atTop.mp hp.2.1 n
  have hu := hp.strict ht he
  refine ⟨j.toNat,by omega,?_⟩
  simpa only [watch, show (j.toNat:ℤ) = j by omega] using hu

end Drawing

end Directions.BandGap.Lift.Rank.Wild
