/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingActive

/-!
# The stationary rows produced by a counterexample
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}


def Paired (x : State B) : Prop :=
  (system B).rank x 1 0 ≠ 0 →
    (system B).Swap x 0 0 1 ∨ (system B).Swap x 0 (-1) 0

structure LimitRows (μ : Measure (State B)) (F : State B → Profile) : Prop where
  stationary : (system B).Stationary μ
  single : ∀ᵐ x ∂μ, (system B).Single x
  paired : ∀ᵐ x ∂μ, Paired x
  plots : ∃ J, ∀ᵐ x ∂μ, (system B).FinitePlots x J
  represents : (system B).Represents μ (fun x => (F x).x) clockData F
  process : Tail.Process μ (fun x => (F x).grid) (fun x => (F x).V) (fun x => (F x).U)
  rows : ∀ᵐ x ∂μ, Tail.Preliminary (F x).grid (F x).V (F x).U (F x).T ∧
    Tail.Readback (F x).grid (F x).V (F x).U (F x).T

instance active_finite : IsFiniteMeasure (activeLaw ν) := by
  unfold activeLaw
  infer_instance

theorem Weak.rows (e : Weak h φ ν) (hp : ∀ᵐ x ∂(ν : Measure (State B)), Paired x)
    (hr : ∃ X, (system B).Marked (activeLaw ν) X clockData ∧
      ∀ᵐ x ∂activeLaw ν, Injective (X x)) :
    ∃ F, LimitRows (activeLaw ν) F := by
  have := e.active_nonzero
  obtain ⟨_,hs,ht,hp',hi⟩ := e.active
  obtain ⟨X,hm,hx⟩ := hr
  obtain ⟨F,hF,he,hq⟩ := hm.rows hs ht hi hx
  refine ⟨F,hs,ht,ae_restrict_of_ae hp,⟨_,hp'⟩,⟨hF.source,hF.ready,?_,hF.shifts⟩,he,hq⟩
  exact hF.agrees.mono fun _ hw => ⟨hw.1,rfl,hw.2.2⟩

theorem paired_closed : IsClosed {x : State B | Paired x} := by
  have h := isClosed_eq (continuous_rank (K := Sensor B) 1 0) (continuous_const (y := (0:ℤ)))
  convert h.union ((swap_closed 0 0 1).union (swap_closed 0 (-1) 0)) using 1
  ext x
  simp only [Set.mem_union,Set.mem_ofPred,Paired,system]
  tauto

end Drawing

end Directions.BandGap.Lift.Rank

