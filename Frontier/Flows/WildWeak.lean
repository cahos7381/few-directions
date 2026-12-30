/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBoundary
public import Lift30.Flows.DrawingWeak
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# A stationary limit for the unrefined sweep
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average Wild.Paths
namespace Drawing

open Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
variable {B : ℝ}

instance borel_state : BorelSpace (State B) := by infer_instance
instance opens_state : OpensMeasurableSpace (State B) := by infer_instance

structure Boards (P : ℕ → Finset ℂ) (B : ℝ) : Prop where
  large : ∀ n, 2 ≤ (P n).card
  regular : ∀ n, Projection.Clean (P n)
  bounded : ∀ n, ∀ x ∈ P n, ‖x‖ ≤ B
  size : Tendsto (fun n => (P n).card) atTop atTop
  count_pos : ∀ n, 0 < count (P n)
  count_size : Tendsto (fun n => count (P n)) atTop atTop
  rate : ∀ n, ((P n).card : ℝ) ≤ |B| * count (P n)

variable {P : ℕ → Finset ℂ} (h : Boards P B)

def sheet (n : ℕ) : Sheet B := ⟨P n,h.regular n,h.bounded n⟩

include h in
theorem box_pos (n : ℕ) : (box (P n)).Nonempty := by
  rw [← card_pos,box_card]
  exact mul_pos (h.count_pos n) (lt_of_lt_of_le (by decide) (h.large n))

def run (n : ℕ) : ProbabilityMeasure (State B) := lawOn (sheet h n) (box_pos h n)

structure Weak (φ : ℕ → ℕ) (ν : ProbabilityMeasure (State B)) : Prop where
  increasing : StrictMono φ
  tends : Tendsto (run h ∘ φ) atTop (𝓝 ν)

theorem weak_subsequence : ∃ φ ν, Weak h φ ν := by
  obtain ⟨ν,_,φ,hh,ht⟩ := isCompact_univ.tendsto_subseq (x := run h) (fun _ => Set.mem_univ _)
  exact ⟨φ,ν,hh,ht⟩

variable {h} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}

theorem Weak.preserves (e : Weak h φ ν) (a : Tail.Window) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hb : ∀ n, ∀ g : C(State B, ℝ),
      |(∫ x, g (shift a x) ∂(run h n : Measure _)) - ∫ x, g x ∂(run h n : Measure _)| ≤
        2 * ‖g‖ / m n) :
    MeasurePreserving (shift a) (ν : Measure (State B)) ν := by
  have ha := continuous_shift (K := Sensor B) a
  refine ⟨ha.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_⟩
  rw [integral_map_of_stronglyMeasurable ha.measurable g.continuous.stronglyMeasurable]
  let F : C(State B, ℝ) := ⟨fun x => g (shift a x), g.continuous.comp ha⟩
  have h₁ := ProbabilityMeasure.tendsto_integral_of_compactSpace F e.tends
  have h₂ := ProbabilityMeasure.tendsto_integral_of_compactSpace g.toContinuousMap e.tends
  have h₃ : Tendsto (fun n => ((m (φ n)):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp e.increasing.tendsto_atTop)
  have hle := le_of_tendsto_of_tendsto ((h₁.sub h₂).abs)
    (h₃.const_div_atTop (2*‖g.toContinuousMap‖)) (Eventually.of_forall fun n => hb _ _)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

theorem Weak.stationary (e : Weak h φ ν) :
    (system B).Stationary (ν : Measure (State B)) := by
  have h₁ := e.preserves (1,0) h.count_size fun n g => first_bound (sheet h n) _ g
  have h₂ := e.preserves (0,1) h.size fun n g => second_bound (sheet h n) _ g
  exact ⟨Rank.Drawing.preserve_shifts (U := (system B).time) h₁
      (continuous_shift (K := Sensor B) (-1,0)).measurable,
    Rank.Drawing.preserve_shifts (U := (system B).space) h₂
      (continuous_shift (K := Sensor B) (0,-1)).measurable,
    fun i j => measurable_rank i j⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
