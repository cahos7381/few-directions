/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildCoords

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average


namespace MeasurableGauge
open Gauge
variable {Ω : Type*} [MeasurableSpace Ω] {σ V : Ω → ℤ → ℝ}

theorem measurable_fits (hs : ∀ i, Measurable fun x => σ x i) (p : ℚ × ℚ) :
    MeasurableSet {x | Gauge.Fits (σ x) p} := by
  simp only [Gauge.Fits,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l => ?_
  exact (measurableSet_lt (hs i) measurable_const).inter
    ((measurableSet_lt measurable_const (hs j)).inter
      ((measurableSet_lt (hs j) (hs k)).inter
        ((measurableSet_lt (hs k) measurable_const).inter
          (measurableSet_lt measurable_const (hs l)))))

theorem measurable_candidate (hs : ∀ i, Measurable fun x => σ x i) (n : ℕ) :
    MeasurableSet {x | Gauge.candidate (σ x) n} := by
  change MeasurableSet ({x | Gauge.Fits (σ x) (cuts n)} ∪ {x | ∃ p, Gauge.Fits (σ x) p}ᶜ)
  rw [Set.ofPred_exists]
  exact (measurable_fits hs _).union (MeasurableSet.iUnion (measurable_fits hs)).compl

theorem measurable_admissible (hs : ∀ i, Measurable fun x => σ x i) (hv : ∀ i, Measurable fun x => V x i)
    (r : ℝ) : MeasurableSet {x | admissible (σ x) (V x) r} := by
  simp only [admissible,Set.ofPred_and,Set.ofPred_exists]
  refine (MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
    (hs i)).inter (MeasurableSet.iUnion fun j => ?_)
  simp only [imp_iff_not_or,Set.ofPred_forall,Set.ofPred_or]
  exact MeasurableSet.iInter fun k =>
    (measurableSet_lt measurable_const (hs k)).compl.union
      (measurableSet_le (hv k) (hv j))

theorem measurable_anchor (hs : ∀ i, Measurable fun x => σ x i) (hv : ∀ i, Measurable fun x => V x i)
    (r : ℝ) : Measurable fun x => anchor (σ x) (V x) r := by
  refine measurable_of_Ioi fun u => ?_
  have he : (fun x => anchor (σ x) (V x) r) ⁻¹' Set.Ioi u =
      ({x | admissible (σ x) (V x) r} ∩ {x | ∃ i, r < σ x i ∧ u < V x i}) ∪
      ({x | admissible (σ x) (V x) r}ᶜ ∩ {_x | u < 0}) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioi,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      Set.mem_ofPred]
    by_cases hx : admissible (σ x) (V x) r
    · simp only [hx,true_and,not_true_eq_false,false_and,or_false]
      constructor
      · intro h
        by_contra! hi
        exact h.not_ge (above hx hi)
      rintro ⟨i,hi,hj⟩
      exact hj.trans_le (below hx hi)
    simp [anchor,hx]
  rw [he,Set.ofPred_exists]
  have hm := measurable_admissible hs hv r
  exact (hm.inter (MeasurableSet.iUnion fun i =>
    (measurableSet_lt measurable_const (hs i)).inter
      (measurableSet_lt measurable_const (hv i)))).union (hm.compl.inter (.const _))

theorem measurable_frame (hs : ∀ i, Measurable fun x => σ x i)
    (hv : ∀ i, Measurable fun x => V x i) (i : ℤ) :
    Measurable (fun x => Gauge.frame (σ x) (V x) i) := by
  refine Measurable.find (p := fun n x => Gauge.candidate (σ x) n)
    (f := fun n x => Gauge.scaled (σ x) (V x) (cuts n) i) ?_
    (measurable_candidate hs) (fun x => exists_index (σ x))
  intro n
  exact ((hv i).sub (measurable_anchor hs hv _)).div
    ((measurable_anchor hs hv _).sub (measurable_anchor hs hv _))

end MeasurableGauge

namespace Drawing
variable {B : ℝ} {μ : Measure (State B)}

theorem measurable_ratios : MeasurableRatios (clockData (B:=B)) :=
  fun e h => (continuous_clock e h).measurable

theorem incidence_measurable (h : (system B).Stationary μ) (i k : ℤ) :
    Measurable (fun x : State B => incidence x i k) :=
  measurable_watch (Y:=watch) (h.measurable_timeOf i k) measurable_ratios.dial

theorem unscaled_measurable (hs : (system B).Stationary μ) (i : ℤ) :
    Measurable (fun x : State B => unscaled x i) := by
  let H := incidence (B:=B)
  have mt := incidence_measurable hs
  have mr (a b : ℤ) : Measurable (fun ω => Recover.readRatio (H ω) a b) :=
    ((mt b 0).sub (mt a b)).div ((mt a 0).sub (mt a b))
  have hx : Measurable (fun ω => Recover.raw (H ω) i) := by
    by_cases he : i = 0
    · simp [Recover.raw,he]
    simp only [Recover.raw,ite_eq_right he]
    exact Measurable.limsup (f:=fun k ω => Recover.readRatio (H ω) i k / Recover.readRatio (H ω) 1 k)
      (fun k => (mr i k).div (mr 1 k))
  exact Measurable.ite (measurableSet_lt (hs.measurable_speed 0) (hs.measurable_speed 1))
    hx.neg hx

theorem X_measurable (h : (system B).Stationary μ) (i : ℤ) :
    Measurable (fun x : State B => X x i) :=
  MeasurableGauge.measurable_frame h.measurable_speed (unscaled_measurable h) i

theorem Y_measurable (h : (system B).Stationary μ) (i : ℤ) :
    Measurable (fun x : State B => Y x i) :=
  ((X_measurable h _).sub (X_measurable h _)).mul (incidence_measurable h i 0)

end Drawing
end Directions.BandGap.Lift.Rank.Wild
