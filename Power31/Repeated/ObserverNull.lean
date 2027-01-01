/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverGate

/-!
# Intensity zero for sighted crossings
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}


theorem measurable_beacon (e : Weak h φ ν) (a : ℕ) (d : ℤ) :
    MeasurableSet {x | (system B).Beacon x a 0 0 d} := by
  have hs := e.stationary
  have heq (i : ℤ) : MeasurableSet {x | (system B).speed x 0 = (system B).speed x i} :=
    measurableSet_eq_fun (hs.measurable_speed _) (hs.measurable_speed _)
  have hfast : MeasurableSet {x | (system B).Fast x a 0 0 d} := by
    simp only [Flow.Fast,Flow.initial,sub_zero,Set.ofPred_forall]
    exact .iInter fun k => .iInter fun s =>
      (heq k).imp ((hs.measurable_swap s k d).imp (measurableSet_le
        (measurable_const (a:=s.natAbs)) measurable_const))
  have hroom : MeasurableSet {x | (system B).Room x a 0 0 d} := by
    simp only [Flow.Room,Flow.initial,sub_zero,Set.ofPred_forall,
      Set.ofPred_exists,Set.ofPred_and]
    refine .iInter fun M => .iInter fun _ => .iUnion fun v => .iUnion fun b =>
      .iUnion fun w => .iUnion fun c => ?_
    exact (heq v).inter ((hs.measurable_swap b v d).inter
      ((measurableSet_lt measurable_const measurable_const).inter
      ((measurableSet_le measurable_const measurable_const).inter
      ((heq w).inter ((hs.measurable_swap c w d).inter
      ((measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_le measurable_const measurable_const)))))))
  have hset : {x | (system B).Beacon x a 0 0 d} =
      {x | (system B).Swap x 0 0 d} ∩
      {x | (system B).speed x 0 < (system B).speed x d} ∩
      {x | (system B).Fast x a 0 0 d} ∩ {x | (system B).Room x a 0 0 d} := by
    ext x
    exact ⟨fun h => ⟨⟨⟨h.crosses,h.order⟩,h.fast⟩,h.room⟩,
      fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [hset]
  exact (((hs.measurable_swap 0 0 d).inter
    (measurableSet_lt (hs.measurable_speed _) (hs.measurable_speed _))).inter hfast).inter hroom

theorem measurable_sight (e : Weak h φ ν) (A : ℝ) (L a C : ℕ) (d : ℤ) :
    MeasurableSet (sight B A L a C d) := by
  simp only [sight,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
  exact (gate_open B A L d).measurableSet.inter ((measurable_beacon e a d).inter
    (.iUnion fun k => .iUnion fun j => (e.stationary.measurable_clear L 0 0 k d j).inter
    (.iInter fun i => .iInter fun _ => e.stationary.measurable_track C i)))

theorem no_sight (e : Weak h φ ν) (hs : SlowLines P D) (ho : ObserverBounds P)
    (L C : ℕ) (hA : 8 ≤ A) (ha : 0 < a) (d : ℤ) :
    ∀ᵐ x ∂(ν : Measure (State B)), x ∉ sight B A L a C d := by
  apply (measure_eq_zero_iff_ae_notMem (μ:=(ν : Measure (State B)))
    (s:=sight B A L a C d)).mp
  refine Flow.null_of_rare_visits (fun T => range T ×ˢ range T) ?_
    (fun v : ℕ × ℕ => e.stationary.root v.1 v.2) (measurable_sight e A L a C d) ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [card_product,card_range]
    positivity
  filter_upwards [e.single,e.stationary.separated e.single e.integrable_step,
    ae_all_iff.mpr (fun q => tracks_count e hs ho q L C hA ha d)] with x hx hsep hc q
  simp only [card_product,card_range,←sq]
  by_cases hroot : ∃ t r, (system B).root x t r ∈ sight B A L a C d
  · obtain ⟨t,r,he⟩ := hroot
    obtain ⟨hthree,hdup⟩ := sight_unpack he hsep
    filter_upwards [hc q hthree hdup] with T hT
    exact (Nat.mul_le_mul_left q (sight_count hsep hx)).trans_lt hT
  push Not at hroot
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp [hroot]
  positivity

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
