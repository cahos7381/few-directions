module

public import Directions.Rotation.Kinetic27Local

/-!
# Distances and scalar probes for moving half-planes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

def below (s b : ℝ) : Set Plane := intercept s ⁻¹' Iic b

def weight (ρ : Measure Plane) (s b : ℝ) (X : Set ℝ) :=
  ρ.real (below s b ∩ (Prod.fst ⁻¹' X))

def level (ρ : Measure Plane) (s b : ℝ) := ρ.real (below s b)

def turn (ρ : Measure Plane) (s b t c : ℝ) :=
  ρ.real (symmDiff (below s b) (below t c))

def probe (ρ : Measure Plane) (s b q : ℝ) :=
  level ρ s b - 2 * weight ρ s b (Iic q)

variable {ρ : Measure Plane} {s t b c q : ℝ} {X : Set ℝ}

theorem below_meas (s b : ℝ) : MeasurableSet (below s b) :=
  intercept_measurable s measurableSet_Iic

theorem below_iff (p : Plane) : p ∈ below s b ↔ p.2 - s*p.1 ≤ b := Iff.rfl

theorem turn_symm (ρ : Measure Plane) (s b t c : ℝ) : turn ρ s b t c = turn ρ t c s b := by
  rw [turn,turn,symmDiff_comm]

theorem turn_self (ρ : Measure Plane) (s b : ℝ) : turn ρ s b s b = 0 := by
  rw [turn,symmDiff_self]
  exact measureReal_empty

theorem turn_pos (ρ : Measure Plane) (s b t c : ℝ) : 0 ≤ turn ρ s b t c := measureReal_nonneg

variable [IsFiniteMeasure ρ]

theorem turn_triangle (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c u d : ℝ) :
    turn ρ s b u d ≤ turn ρ s b t c + turn ρ t c u d :=
  measureReal_symmDiff_le _

theorem level_diff (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ) :
    |level ρ s b - level ρ t c| ≤ turn ρ s b t c :=
  abs_measureReal_sub_le_measureReal_symmDiff (below_meas s b).nullMeasurableSet
    (below_meas t c).nullMeasurableSet

theorem weight_diff (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ)
    (hx : MeasurableSet X) :
    |weight ρ s b X - weight ρ t c X| ≤
      ρ.real (symmDiff (below s b) (below t c) ∩ (Prod.fst ⁻¹' X)) := by
  rw [inter_symmDiff_distrib_right]
  exact abs_measureReal_sub_le_measureReal_symmDiff
    ((below_meas s b).inter (measurable_fst hx)).nullMeasurableSet
    ((below_meas t c).inter (measurable_fst hx)).nullMeasurableSet

theorem weight_le_turn (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ)
    (hx : MeasurableSet X) :
    |weight ρ s b X - weight ρ t c X| ≤ turn ρ s b t c :=
  (weight_diff ρ s b t c hx).trans (measureReal_mono inter_subset_left)

theorem split_mass (ρ : Measure Plane) [IsFiniteMeasure ρ] (S : Set Plane) (q : ℝ) :
    ρ.real (S ∩ (Prod.fst ⁻¹' Iic q)) + ρ.real (S ∩ (Prod.fst ⁻¹' Ioi q)) = ρ.real S := by
  rw [← compl_Iic,preimage_compl,← sdiff_eq]
  exact measureReal_inter_add_sdiff (measurable_fst measurableSet_Iic)

theorem weight_halves (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b q : ℝ) :
    weight ρ s b (Iic q) + weight ρ s b (Ioi q) = level ρ s b :=
  split_mass ρ (below s b) q

theorem probe_le_turn (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c q : ℝ) :
    |probe ρ s b q - probe ρ t c q| ≤ turn ρ s b t c := by
  have h₁ := abs_le.mp (weight_diff ρ s b t c (measurableSet_Iic (a := q)))
  have h₂ := abs_le.mp (weight_diff ρ s b t c (measurableSet_Ioi (a := q)))
  have h₃ := split_mass ρ (symmDiff (below s b) (below t c)) q
  unfold probe turn
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,
    weight_halves ρ s b q,weight_halves ρ t c q]

theorem weigh_change {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {A B : Set α} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real B - μ.real A = μ.real (B \ A) - μ.real (A \ B) := by
  have hu := measureReal_sdiff_add_inter (μ := μ) (s := B) ha
  rw [inter_comm] at hu
  linarith only [hu,measureReal_sdiff_add_inter (μ := μ) (s := A) hb]

theorem turn_split (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ) :
    turn ρ s b t c = ρ.real (below s b \ below t c) + ρ.real (below t c \ below s b) :=
  measureReal_symmDiff_eq (below_meas _ _) (below_meas _ _)

theorem level_change (ρ : Measure Plane) [IsFiniteMeasure ρ] (s b t c : ℝ) :
    level ρ t c - level ρ s b =
      ρ.real (below t c \ below s b) - ρ.real (below s b \ below t c) :=
  weigh_change ρ (below_meas _ _) (below_meas _ _)

end Directions.Kinetic
