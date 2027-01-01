/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkScene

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

abbrev Trials (x : State B) (L : ℝ) (N : ℕ → ℕ) (d : ℕ → Tail.Window → Paint)
    (π : ProbabilityMeasure (Scene B)) :=
  Square.Limit (move B).time (move B).space (fun n => 5*N n)
    (fun n => decorate L x (d n)) π

theorem subseq (x : State B) (L : ℝ) (N : ℕ → ℕ) (d : ℕ → Tail.Window → Paint) :
    ∃ π : ProbabilityMeasure (Scene B), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Trials x L (N ∘ φ) (d ∘ φ) π :=
  Square.subsequence (move B).time (move B).space (fun n => 5*N n)
    (fun n => decorate L x (d n))

theorem Trials.stationary (h : Trials x L N d π) (hN : Tendsto N atTop atTop) :
    (move B).Stationary (π:Measure (Scene B)) := by
  have hs := Square.Limit.stationary h (Square.times_five hN) (move B).comm
    (fun i => Paths.continuous_shift (i,0)) (fun i => Paths.continuous_shift (0,i))
  exact ⟨hs.1,hs.2,fun j i => Paths.measurable_rank j i⟩

theorem Trials.map (h : Trials x L N d π) (hN : Tendsto N atTop atTop) (hx : Start L x) :
    (π:Measure (Scene B)).map (view B) = (law L x:Measure (Saved B)) :=
  Square.Limit.projection (T:=(system B).time) (S:=(system B).space) (f:=save L)
    (ω:=x) h (view B) (fun n => decorated x L (d n)) (hx.tends.comp (Square.times_five hN))

structure TrueBase (L : ℝ) (y : Scene B) : Prop where
  known : Nice L (ground y)
  marked : ∀ j i, badge y (j,i) = notice L ((system B).root (ground y) j i)

theorem Trials.truth (h : Trials x L N d π) (hN : Tendsto N atTop atTop) (hx : Start L x) :
    ∀ᵐ y ∂(π:Measure (Scene B)), TrueBase L y := by
  have hg := Trials.stationary h hN
  have hs : ∀ᵐ y ∂(π:Measure (Scene B)), Saved.ok L (seen y) := by
    apply ae_of_ae_map (f:=view B) (view B).continuous.measurable.aemeasurable
    rw [Trials.map h hN hx]
    exact hx.ok
  have he : ∀ᵐ y ∂(π:Measure (Scene B)), ∀ j i,
      Saved.ok L (seen ((move B).root y j i)) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (hg.root j i).quasiMeasurePreserving.ae hs
  filter_upwards [hs,he] with y hy hh
  refine ⟨hy.1,fun j i => ?_⟩
  have ht := (hh j i).2
  simp only [seen,ground_root,badge_root] at ht
  exact ht

theorem TrueBase.valid (h : TrueBase L y) : Paths.Valid y.1 := h.known.valid

theorem TrueBase.signal (h : TrueBase L y) (j i : ℤ) :
    ((badge y (j,i)).2.2:ℝ) =
      Walking.signal L ((system B).root (ground y) j i) := by
  rw [h.marked,notice_signal]

theorem TrueBase.member (h : TrueBase L y) (i : ℤ) :
    (badge y (0,i)).1 = true ↔ i ∈ people (ground y) L := by
  rw [h.marked,notice_in,Flow.root,(system B).time.zero]
  simp only [people,Set.mem_ofPred_eq,velocity_space,zero_add]

theorem TrueBase.live (h : TrueBase L y) (j i : ℤ) :
    (badge y (j,i)).2.1 = true ↔ j ∈ labels (ground y) L := by
  rw [h.marked,notice_live,live_at]

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
