/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankLayer

public import Lift30.Ranks.RankPreliminary

/-!
# Primitive marked profiles and their law under changes of origin
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

structure Profile where
  d : Diagram
  matchings : d.Matching
  x : ℤ → ℝ
  θ : Ratios
  exists_clock : ∃ t, Observes θ t

namespace Profile

def grid (p : Profile) := p.d.grid p.matchings

def σ (p : Profile) (i : ℤ) :=
  limsup (fun n : ℕ => (p.d.rank n i:ℝ)/(n:ℝ)) atTop

def V (p : Profile) (i : ℤ) := -p.σ i

def second (p : Profile) := reference p.d p.x (dial p.θ)

def U (p : Profile) := reference p.d p.V (clock p.θ)

def T (p : Profile) := clock p.θ

def scale (p : Profile) := p.exists_clock.choose_spec.scale

def Drawn (p : Profile) : Prop :=
  ∃ t X Y : Clock, Layered p.θ t ∧ Ranked p.d X ∧ Realizes p.d t X Y ∧
    ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (p.x i))

structure Ready (p : Profile) : Prop where
  initial : ∀ i, p.d.rank 0 i = i
  motion : p.d.Motion
  drift : ∃ v, p.d.Drifts v ∧ Injective v
  marked : Injective p.x
  drawn : p.Drawn

structure Recenter (p q : Profile) (w : Tail.Window) (e : ℤ ≃ ℤ) : Prop where
  ranks : ∀ j i, q.d.rank j (e i) = p.d.rank (w.1+j) i - w.2
  marks : ∀ i, q.x (e i) = p.x i
  ratios : Rotated p.θ q.θ w.1

def HasPeak (p : Profile) := ∃ h, Peak p.θ h

def Timed (p : Profile) :=
  p.HasPeak ∧ Physical p.d p.x p.second (dial p.θ) p.σ

def Normal (p : Profile) :=
  p.Timed ∧ ∃ a, Calibrated p.x p.second (dial p.θ) p.σ a (clockSpeed p.θ)

end Profile

structure Source {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : Ω → Profile) : Prop where
  rank : ∀ j i, Measurable (fun ω => (P ω).d.rank j i)
  marks : ∀ i, Measurable (fun ω => (P ω).x i)
  ratios : MeasurableRatios (fun ω => (P ω).θ)
  move : ∀ w : Tail.Window, ∃ f : Ω → Ω, MeasurePreserving f μ μ ∧
    ∀ᵐ ω ∂μ, ∃ e, (P ω).Recenter (P (f ω)) w e

end Directions.BandGap.Lift.Rank
