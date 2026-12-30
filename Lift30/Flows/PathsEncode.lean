/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PathsFlow

/-!
# Equivariant encoding of an integer flow by marked displacements
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
namespace Paths

variable {Ω K : Type*}

def trajectory (P : Flow Ω) (ω : Ω) : Tracks :=
  ⟨(fun w j => ⟨P.rank (P.root ω w.1 w.2) j 0, mem_Icc.mpr <| abs_le.mp <|
    by simpa using P.displacement (P.root ω w.1 w.2) j 0⟩ : Record), by
    rintro ⟨a,b⟩ t j
    let x := P.root ω a b
    change P.rank x (t+j) 0 = P.rank x t 0 + P.rank (P.root ω (a+t) (b+P.rank x t 0)) j 0
    have he := P.rank_follow x t j
    change P.rank (P.root (P.root ω a b) t (P.rank x t 0)) j 0 = _ at he
    rw [P.root_root] at he
    omega⟩

def encode (P : Flow Ω) (mark : Ω → K) (ω : Ω) : World K :=
  (trajectory P ω, fun w => mark (P.root ω w.1 w.2))

theorem rank_encode (P : Flow Ω) (mark : Ω → K) (ω : Ω) (j i : ℤ) :
    (flow K).rank (encode P mark ω) j i = P.rank ω j i := by
  change i + P.rank (P.root ω 0 i) j 0 = _
  rw [Flow.root, P.time.zero, P.spatial, zero_add, add_sub_cancel]

theorem encode_root (P : Flow Ω) (mark : Ω → K) (ω : Ω) (t k : ℤ) :
    encode P mark (P.root ω t k) = shift (t,k) (encode P mark ω) := by
  apply Prod.ext
  · apply Subtype.ext
    funext w j
    apply Subtype.ext
    exact congrArg (fun x => P.rank x j 0) (P.root_root ω t k w.1 w.2)
  · funext w
    exact congrArg mark (P.root_root ω t k w.1 w.2)

theorem encode_time (P : Flow Ω) (mark : Ω → K) (ω : Ω) (t : ℤ) :
    (flow K).time.move t (encode P mark ω) = encode P mark (P.time.move t ω) := by
  simpa only [Flow.root, P.space.zero] using! (encode_root P mark ω t 0).symm

theorem encode_space (P : Flow Ω) (mark : Ω → K) (ω : Ω) (k : ℤ) :
    (flow K).space.move k (encode P mark ω) = encode P mark (P.space.move k ω) := by
  simpa only [Flow.root, P.time.zero] using! (encode_root P mark ω 0 k).symm

@[simp] theorem encode_zero (P : Flow Ω) (mark : Ω → K) (ω : Ω) :
    (encode P mark ω).2 0 = mark ω := by
  change mark (P.root ω 0 0) = _
  rw [Flow.root, P.time.zero, P.space.zero]

variable [MeasurableSpace Ω] [MeasurableSpace K] {μ : Measure Ω} {P : Flow Ω}

theorem measurable_trajectory (h : P.Stationary μ) : Measurable (trajectory P) := by
  have ht : Measurable (fun ω => (trajectory P ω).val) := by
    refine Measurable.of_eval fun w => Measurable.of_eval fun j => ?_
    exact ((h.ranks j 0).comp (h.root w.1 w.2).measurable).subtype_mk
  exact ht.subtype_mk

theorem measurable_encode (h : P.Stationary μ) {m : Ω → K} (hm : Measurable m) :
    Measurable (encode P m) :=
  (measurable_trajectory h).prodMk
    (Measurable.of_eval fun w => hm.comp (h.root w.1 w.2).measurable)

variable [MetricSpace K] [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] [Nonempty K]

/-- A version of the two-axis empirical law of a marked flow. -/
theorem empirical_encoding (h : P.Stationary μ) {m : Ω → K} (hm : Measurable m) :
    ∃ ν : Ω → ProbabilityMeasure (World K), Measurable ν ∧
      μ.bind (fun ω => (ν ω : Measure (World K))) = μ.map (encode P m) ∧
      ∀ᵐ ω ∂μ, Tendsto (squareSample P.time P.space (encode P m) ω) atTop (𝓝 (ν ω)) ∧
        (flow K).Stationary (ν ω : Measure (World K)) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (World K)
  have he := measurable_encode h hm
  refine ⟨squareLaw _ _ (encode P m), measurable_squareLaw h.time h.space he,
    square_mean h.time h.space he, ?_⟩
  have hs := square_preserves h.time h.space he P.comm (flow K).time (flow K).space
    (fun i => continuous_shift (i,0)) (fun k => continuous_shift (0,k))
    (fun i x => encode_time P m x i) (fun i x => encode_space P m x i)
  filter_upwards [squareSample_limit h.time h.space he,hs] with ω hω hp
  exact ⟨hω, hp.1, hp.2, fun i j => (continuous_rank i j).measurable⟩

end Paths

end Directions.BandGap.Lift.Rank
