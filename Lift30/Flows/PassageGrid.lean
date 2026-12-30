/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.PassageCenter

/-!
# The temporal and spatial centered tests
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Passage

open MeasureTheory Topology Function
open _root_.Lift30.Row

open Rank Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} 
  {F : Flow Ω} {P : Ω → Profile} {R : Ω → CrossingRow}
  {p : Profile} {r : CrossingRow}

variable {E : Type*} [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {V : Ω → ℤ → E} {η : Ω → ProbabilityMeasure (ℝ × E)}
  {Q : ∀ x, (R x).Schedule} {c : ℕ → ℝ × E} {n : ℕ} {k : ℕ × ℕ}


def column (F : Flow Ω) (Q : ∀ x, (R x).Schedule) (V : Ω → ℤ → E) (c : ℕ → ℝ × E)
    (n : ℕ) (k : ℕ × ℕ) (x : Ω) (j : ℤ) :=
  upper F.space.pos (record Q V c n k) (F.time.move j x)

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [MeasurableSpace Ω] in
theorem column_bound (x : Ω) (j : ℤ) : |column F Q V c n k x j| ≤ 1 :=
  abs_upper_le record_bound F.space.pos _

theorem Rows.measurable_col (h : Rows μ P R) (m : Population μ F P V η) :
    Measurable (upper F.space.pos (record Q V c n k)) :=
  measurable_upper (m.rows.stationary.space 1).measurable (h.measurable_record m)

variable [IsFiniteMeasure μ]

theorem Rows.center_clock (h : Rows μ P R) (m : Population μ F P V η) :
    StationaryTest μ (clockTest (lawMeasure η) c (column F Q V c) n k) := by
  have hg := h.measurable_col (Q := Q) (c := c) (n := n) (k := k) m
  refine stationary_center m.rows.stationary.time hg
    (abs_upper_le record_bound F.space.pos) ?_ ?_
  · intro j
    exact (hg.comp (m.rows.stationary.time j).measurable).sub
      (measurable_intensity m.law.measurable c n k)
  filter_upwards [h.intensity (Q := Q) (c := c) (n := n) (k := k) m] with x hx i
  rw [hx]
  rfl

theorem Rows.center_grid (h : Rows μ P R) (m : Population μ F P V η) :
    StationaryGrid μ (cellTest Q V c (column F Q V c) n k) := by
  have hg := h.measurable_col (Q := Q) (c := c) (n := n) (k := k) m
  have hm (i j : ℤ) : Measurable (fun x => cellTest Q V c (column F Q V c) n k x i j) :=
    (h.measurable_entry m.stable.measurable i j).sub
      (hg.comp (m.rows.stationary.time j).measurable)
  have hh (j : ℤ) := ae_all_iff.mpr
    (h.record_root (Q := Q) (c := c) (n := n) (k := k) m j)
  refine ⟨hm,?_,?_⟩
  · refine stationary_center m.rows.stationary.space
      (h.measurable_record (Q := Q) (c := c) (n := n) (k := k) m)
      record_bound (fun i => hm i 0) ?_
    filter_upwards [hh 0] with x hx i
    have he := hx i
    rw [Flow.root,F.time.zero] at he
    rw [he,cellTest,column,F.time.zero]
    rfl
  intro j
  have ht := m.rows.stationary.time j
  refine ⟨_,ht,?_⟩
  filter_upwards [ht.quasiMeasurePreserving.ae (hh 0),hh j] with x hx hy i
  have he := hx i
  rw [Flow.root,F.time.zero] at he
  change entry (Q _) _ _ _ _ i 0 - column F Q V c n k _ 0 = entry (Q x) _ _ _ _ i j - _
  rw [← he,← hy i,column,F.time.zero]
  rfl

end Directions.BandGap.Lift.Passage
