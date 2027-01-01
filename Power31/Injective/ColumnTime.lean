/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnRobust

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open _root_.Lift30.Second

namespace Column
variable {L : ℝ} {d m n K : ℕ} {t a b : ℤ}

theorem live_measurable (h : (system B).Stationary μ) (L : ℝ) :
    MeasurableSet {x : State B | Live L x} := by
  unfold Live
  rw [Set.ofPred_exists]
  exact .iUnion fun i => part_measurable h L i

theorem bright_measurable (h : (system B).Stationary μ) (L : ℝ) (d : ℕ) :
    MeasurableSet {x : State B | Bright L d x} := by
  simp only [Bright,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  refine .iUnion fun N => .iInter fun m => .iInter fun _ => ?_
  exact measurableSet_le measurable_const (measurable_const.mul (count_measurable h L m))

theorem pair_measurable (h : (system B).Stationary μ) (L : ℝ) (K m : ℕ) (U : Finset ℤ) :
    MeasurableSet {x : State B | Pair L K x m U} := by
  simp only [Pair,Set.ofPred_exists,Set.ofPred_and]
  refine .iUnion fun i => (MeasurableSet.const _).inter <|
    .iUnion fun j => (MeasurableSet.const _).inter <| (MeasurableSet.const _).inter <|
      (MeasurableSet.const _).inter ?_
  exact (link_measurable h L i j).inter (separated_measurable h L i j K)

theorem robust_measurable (h : (system B).Stationary μ) (L : ℝ) (d K : ℕ) :
    MeasurableSet {x : State B | Robust L d K x} := by
  unfold Robust
  rw [Set.ofPred_forall]
  refine .iInter fun m => (MeasurableSet.const _).imp ?_
  rw [Set.ofPred_forall]
  exact .iInter fun U => (MeasurableSet.const _).imp (pair_measurable h L K m U)

theorem scarce_measurable (h : (system B).Stationary μ) (L : ℝ) (d K : ℕ) :
    MeasurableSet {x : State B | Scarce L d K x} := by
  unfold Scarce
  rw [Set.ofPred_forall]
  refine .iInter fun m => (MeasurableSet.const _).imp ?_
  exact measurableSet_le (measurable_const.mul (count_measurable h L m)) measurable_const

theorem ready_measurable (h : (system B).Stationary μ) (L : ℝ) (d K : ℕ) :
    MeasurableSet {x : State B | Ready L d K x} :=
  ((bright_measurable h L d).imp (robust_measurable h L d K)).inter
    ((bright_measurable h L d).compl.imp (scarce_measurable h L d K))

def first (L : ℝ) (d : ℕ) (t : ℤ) :=
  {x : State B | Live L (row x t) ∧ ¬Bright L d (row x t)}

def last (L : ℝ) (d K : ℕ) (t : ℤ) :=
  {x : State B | ¬ Ready L d K (row x t)}

theorem first_stationary (h : (system B).Stationary μ) (L : ℝ) (d : ℕ) :
    Rank.Stationary μ (first L d) := by
  refine ⟨fun t => (h.root t 0).measurable
    ((live_measurable h L).inter (bright_measurable h L d).compl),
    fun t => ⟨_,h.root t 0,?_⟩⟩
  filter_upwards with x i
  simp only [first,Set.mem_ofPred_eq,row_row]

theorem last_stationary (h : (system B).Stationary μ) (L : ℝ) (d K : ℕ) :
    Rank.Stationary μ (last L d K) := by
  refine ⟨fun t => (h.root t 0).measurable (ready_measurable h L d K).compl,
    fun t => ⟨_,h.root t 0,?_⟩⟩
  filter_upwards with x i
  simp only [last,Set.mem_ofPred_eq,row_row]

structure Steady (L : ℝ) (x : State B) : Prop where
  one : Rank.Thin (first L) x
  two : ∀ d, Rank.Thin (last L d) x

theorem steady [IsFiniteMeasure μ] (h : (system B).Stationary μ)
    (hd : ∀ᵐ x ∂μ, Drawn x) (L : ℝ) : ∀ᵐ x ∂μ, Steady L x := by
  have he := good h hd L
  have hf : ∀ᵐ x ∂μ, Rank.Thin (first L) x := by
    apply Rank.thin_ae (first_stationary h L)
    · intro n m hnm x hx
      exact ⟨hx.1,fun hn => hx.2 (Bright.mono hn hnm)⟩
    filter_upwards [he] with x hx
    simp only [first,row_zero,Set.mem_ofPred_eq]
    by_cases hl : Live L x
    · obtain ⟨d,hb⟩ := hx.bright hl
      filter_upwards [eventually_ge_atTop d] with n hn
      exact fun h' => h'.2 (hb.mono hn)
    exact Eventually.of_forall fun _ h' => hl h'.1
  have hl : ∀ᵐ x ∂μ, ∀ d, Rank.Thin (last L d) x := by
    apply ae_all_iff.mpr
    intro d
    apply Rank.thin_ae (last_stationary h L d)
    · intro n m hnm x hx h'
      exact hx (Ready.mono h' hnm)
    filter_upwards [he] with x hx
    simpa only [last,row_zero,Set.mem_ofPred_eq,not_not] using hx.ready d
  filter_upwards [hf,hl] with x h₁ h₂
  exact ⟨h₁,h₂⟩

end Column
end Drawing
end Directions.BandGap.Lift.Rank.Wild
