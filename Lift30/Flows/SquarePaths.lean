module

public import Lift30.Flows.SquareVisit
public import Lift30.Flows.PathsEncode

/-! # Varying square laws on marked rank paths -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open scoped ENNReal
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
open Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Square

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {N : ℕ → ℕ} {x : ℕ → World K} {π : ProbabilityMeasure (World K)}

def PathLimit (N : ℕ → ℕ) (x : ℕ → World K) (π : ProbabilityMeasure (World K)) : Prop :=
  Tendsto (fun n => squareSample (flow K).time (flow K).space id (x n) (5*N n)) atTop (𝓝 π)

theorem path_subsequence (N : ℕ → ℕ) (x : ℕ → World K) :
    ∃ π : ProbabilityMeasure (World K), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      PathLimit (N ∘ φ) (x ∘ φ) π := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  exact subsequence (flow K).time (flow K).space (fun n => 5*N n) x

theorem times_five {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => 5*N n) atTop atTop :=
  tendsto_atTop_mono (f:=N) (fun _ => by omega) hN

theorem PathLimit.stationary (h : PathLimit N x π) (hN : Tendsto N atTop atTop) :
    (flow K).Stationary (π:Measure (World K)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  have hs := Limit.stationary (N:=fun n => 5*N n) (x:=x) (π:=π) h
    (times_five hN) (flow K).comm (fun i => continuous_shift (i,0))
      (fun i => continuous_shift (0,i))
  exact ⟨hs.1,hs.2,fun j i => (continuous_rank j i).measurable⟩

def PathVisit (N : ℕ → ℕ) (x : ℕ → World K) (y : World K) : Prop :=
  ∃ (φ : ℕ → ℕ) (t a : ℕ → ℤ), Tendsto φ atTop atTop ∧
    (∀ m, t m ∈ Tail.axis (5*N (φ m))) ∧ (∀ m, a m ∈ Tail.axis (5*N (φ m))) ∧
    Tendsto (fun m => shift (t m,a m) (x (φ m))) atTop (𝓝 y)

theorem PathLimit.visits (h : PathLimit N x π) :
    ∀ᵐ y ∂(π:Measure (World K)), PathVisit N x y := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  have hs := Limit.ae_realized (U:=(flow K).time) (V:=(flow K).space)
    (N:=fun n => 5*N n) (x:=x) (π:=π) h
  filter_upwards [hs] with y hy
  obtain ⟨φ,t,a,hφ,ht,ha,he⟩ := hy
  exact ⟨φ,t,a,hφ,ht,ha,he.congr' (Eventually.of_forall (fun _ => root_eq _ _ _))⟩

theorem PathLimit.scaled (h : PathLimit N x π) (hN : Tendsto N atTop atTop)
    (f : C(World K,ℝ)) :
    Tendsto (fun n => (∑ t ∈ Tail.axis (5*N n),∑ i ∈ range (2*(5*N n)+1),
      f (shift (t,(i:ℤ)-(5*N n:ℕ)) (x n)))/(N n:ℝ)^2)
      atTop (𝓝 (∫ y, f y ∂((100:ℝ≥0∞) • (π:Measure (World K))))) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  have ht := Limit.scaled (U:=(flow K).time) (V:=(flow K).space) (x:=x) (π:=π) h hN f
  refine ht.congr' (Eventually.of_forall ?_)
  intro n
  congr 1
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => congrArg f (root_eq _ _ _)

variable {L : Type*} [MetricSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]

theorem PathLimit.projection (h : PathLimit N x π) (hN : Tendsto N atTop atTop)
    (p : C(World K,World L)) {Ω : Type*} {P : Flow Ω} {f : Ω → World L} {ω : Ω}
    {ν : ProbabilityMeasure (World L)}
    (he : ∀ n t a, p (shift (t,a) (x n)) = f (P.root ω t a))
    (hl : Tendsto (squareSample P.time P.space f ω) atTop (𝓝 ν)) :
    (π:Measure (World K)).map p = (ν:Measure (World L)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  let _ := TopologicalSpace.metrizableSpaceMetric (World L)
  refine Limit.projection (U:=(flow K).time) (V:=(flow K).space)
    (N:=fun n => 5*N n) (x:=x) (π:=π) (ω:=ω) (T:=P.time) (S:=P.space)
    (f:=f) h p ?_ (hl.comp (times_five hN))
  intro n t a
  exact (congrArg p (root_eq _ _ _)).trans (he n t a)

end Lift30.Square
