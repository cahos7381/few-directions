/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.WildBudget
public import Lift30.Flows.DrawingProbability

/-!
# Transfer of open events and consistency of all partial trajectories
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem run_mass (h : Boards P B) (n : ℕ) {A : Set (State B)} (ha : MeasurableSet A) :
    (run h n : Measure _).real A =
      (#{w ∈ box (P n) | (sheet h n).state w ∈ A} : ℝ) / (box (P n)).card := by
  rw [← integral_indicator_one ha, div_eq_inv_mul]
  unfold run lawOn
  erw [integral_sample (box (P n)) (box_pos h n) ((sheet h n).state) (A.indicator 1)]
  simp only [Set.indicator_apply, Pi.one_apply, sum_boole, sheet]
  congr 3

theorem Weak.open_upper (e : Weak h φ ν) {A : Set (State B)} (ha : IsOpen A)
    {c : ℝ} (hc : 0 ≤ c)
    (hh : ∀ᶠ n in atTop, (run h n : Measure _).real A ≤ c) :
    (ν : Measure _).real A ≤ c := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto e.tends ha).trans
  refine liminf_le_of_frequently_le ?_ (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun _ => bot_le))
  apply Eventually.frequently
  exact (e.increasing.tendsto_atTop.eventually hh).mono fun _ hn =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr hn

theorem Weak.closed_lower (e : Weak h φ ν) {A : Set (State B)} (ha : IsClosed A)
    {c : ℝ} (hh : ∀ᶠ n in atTop, c ≤ (run h n : Measure _).real A) :
    c ≤ (ν : Measure _).real A := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto e.tends ha)
  refine le_limsup_of_frequently_le ?_ (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun _ => le_top))
  apply Eventually.frequently
  exact (e.increasing.tendsto_atTop.eventually hh).mono fun _ hn =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn

theorem Weak.avoid (e : Weak h φ ν) {A : Set (State B)} (ha : IsOpen A)
    (hh : ∀ᶠ n in atTop, ∀ w ∈ box (P n), (sheet h n).state w ∉ A) :
    ∀ᵐ x ∂(ν : Measure (State B)), x ∉ A := by
  apply measure_eq_zero_iff_ae_notMem.mp
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (e.open_upper ha le_rfl ?_) measureReal_nonneg
  filter_upwards [hh] with n hn
  have hf : {w ∈ box (P n) | (sheet h n).state w ∈ A} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hv
    exact hn v hw hw'
  rw [run_mass h n ha.measurableSet,hf]
  simp

theorem Weak.consistent (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Consistent x.1 := by
  have hc : IsClosed {x : State B | Consistent x.1} :=
    closed_consistent.preimage continuous_fst
  filter_upwards [e.avoid hc.isOpen_compl (Eventually.of_forall fun n w _ hf =>
    hf ((sheet h n).valid_state w).1)] with x hx
  exact not_not.mp hx

theorem Weak.interior (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), flag x 0 = true := by
  have hc : IsClosed {x : State B | flag x 0 = true} :=
    isClosed_eq (continuous_flag 0) continuous_const
  filter_upwards [e.avoid hc.isOpen_compl (Eventually.of_forall fun n w hw hf =>
    hf (((sheet h n).flag_iff w 0).mpr (by rw [add_zero]; exact hw)))] with x hx
  exact not_not.mp hx

end Drawing

end Directions.BandGap.Lift.Rank.Wild
