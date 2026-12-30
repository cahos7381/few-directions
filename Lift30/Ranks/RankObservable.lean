/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankMotion

/-!
# Measurability from the ranks, the marks and the bounded gap ratios
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Profile}

theorem measurable_watch {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [MeasurableSpace β] {L : Ω → α} {Y : Ω → α → β}
    (hl : Measurable L) (hy : ∀ i, Measurable (fun ω => Y ω i)) :
    Measurable (fun ω => Y ω (L ω)) := by
  intro S hS
  have he : (fun ω => Y ω (L ω)) ⁻¹' S =
      ⋃ i, (L ⁻¹' {i}) ∩ ((fun ω => Y ω i) ⁻¹' S) := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨L ω,rfl,h⟩
    intro h
    obtain ⟨i,hi,hm⟩ := Set.mem_iUnion.mp h
    change L ω = i at hi
    subst i
    exact hm
  rw [he]
  exact .iUnion fun i => (hl (measurableSet_singleton i)).inter (hy i hS)

namespace Source

theorem measurable_hit (h : Source μ P) {i k : ℤ} (hi : i ≠ k) :
    Measurable (fun ω => (P ω).d.hit i k) := by
  apply measurable_to_countable'
  intro j
  have he : (fun ω => (P ω).d.hit i k) ⁻¹' {j} =
      {ω | Flip ((P ω).d.rank j) ((P ω).d.rank (j+1)) i k} := by
    ext ω
    change (P ω).d.hit i k = j ↔ Flip _ _ i k
    rw [(P ω).d.order (by omega) hi]
    omega
  rw [he]
  exact ((measurableSet_lt (h.rank j i) (h.rank j k)).inter
    (measurableSet_lt (h.rank (j+1) k) (h.rank (j+1) i))).union
    ((measurableSet_lt (h.rank j k) (h.rank j i)).inter
    (measurableSet_lt (h.rank (j+1) i) (h.rank (j+1) k)))

theorem measurable_sigma (h : Source μ P) (i : ℤ) : Measurable (fun ω => (P ω).σ i) :=
  Measurable.limsup (f:=fun n ω => ((P ω).d.rank (n:ℕ) i:ℝ)/(n:ℝ))
    (fun n => ((show Measurable (fun j : ℤ => (j:ℝ)) from .of_discrete).comp (h.rank n i)).div
      measurable_const)

theorem measurable_speed (h : Source μ P) (i : ℤ) : Measurable (fun ω => (P ω).V i) :=
  (h.measurable_sigma i).neg

theorem measured_reference (h : Source μ P) {X τ : Ω → ℤ → ℝ}
    (hx : ∀ i, Measurable (fun ω => X ω i)) (ht : ∀ i, Measurable (fun ω => τ ω i))
    (i : ℤ) : Measurable (fun ω => reference (P ω).d (X ω) (τ ω) i) := by
  by_cases hi : i = 0
  · subst i
    simp [reference]
  exact ((hx i).sub (hx 0)).mul (measurable_watch (h.measurable_hit hi) ht)

theorem measurable_second (h : Source μ P) (i : ℤ) :
    Measurable (fun ω => (P ω).second i) :=
  h.measured_reference (X:=fun ω => (P ω).x) (τ:=fun ω => dial (P ω).θ)
    h.marks h.ratios.dial i

theorem measurable_U (h : Source μ P) (i : ℤ) : Measurable (fun ω => (P ω).U i) :=
  h.measured_reference (X:=fun ω => (P ω).V) (τ:=fun ω => (P ω).T)
    h.measurable_speed h.ratios.clock i

theorem observable (h : Source μ P) : Scale.Observable (fun ω => (P ω).scale) :=
  fun i j => measurableSet_lt (h.ratios i j) measurable_const

end Source
end Directions.BandGap.Lift.Rank
