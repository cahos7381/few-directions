/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingBoundary
public import Lift30.Flows.ProjectionBoards
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak limits of uniform time and space rank samples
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

instance borel_state : BorelSpace (State B) := by infer_instance
instance opens_state : OpensMeasurableSpace (State B) := by infer_instance

variable {P : ℕ → Finset ℂ} (h : Boards P B)

def sheet (n : ℕ) : Sheet B := ⟨P n,h.regular n,h.cap n,h.bounded n⟩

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

theorem preserve_shifts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Axis X} (h₁ : MeasurePreserving U.pos μ μ) (h₂ : Measurable U.neg) :
    U.Preserves μ := by
  have hm : MeasurePreserving U.neg μ μ := by
    refine ⟨h₂, ?_⟩
    calc
      μ.map U.neg = (μ.map U.pos).map U.neg := by rw [h₁.map_eq]
      _ = μ := by rw [Measure.map_map h₂ h₁.measurable, U.inverse.id, Measure.map_id]
  intro j
  rcases le_total 0 j with hj|hj
  · have he : U.move j = U.pos^[j.toNat] := by
      funext x
      rw [← U.nat_move,Int.toNat_of_nonneg hj]
    exact he.symm ▸ h₁.iterate _
  · have he : U.move j = U.neg^[(-j).toNat] := by
      funext x
      rw [← U.neg_move,Int.toNat_of_nonneg (neg_nonneg.mpr hj),neg_neg]
    exact he.symm ▸ hm.iterate _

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
  exact ⟨preserve_shifts (U := (system B).time) h₁
      (continuous_shift (K := Sensor B) (-1,0)).measurable,
    preserve_shifts (U := (system B).space) h₂
      (continuous_shift (K := Sensor B) (0,-1)).measurable,
    fun i j => (continuous_rank i j).measurable⟩

end Drawing

end Directions.BandGap.Lift.Rank

