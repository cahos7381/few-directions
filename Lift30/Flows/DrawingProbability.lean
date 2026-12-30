/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingWeak

/-!
# Portmanteau estimates and the interior of the sampled chart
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

theorem Weak.samples (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure _), x ∈ closure (Drawing.samples B) := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  have ha := (isClosed_closure (s := Drawing.samples B)).isOpen_compl
  apply le_antisymm _ measureReal_nonneg
  apply e.open_upper ha le_rfl
  filter_upwards with n
  rw [run_mass h n ha.measurableSet]
  have hf : {w ∈ box (P n) | (sheet h n).state w ∈ (closure (Drawing.samples B))ᶜ} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hw,hw'⟩ := mem_filter.mp hv
    exact hw' (subset_closure ⟨sheet h n,v,hw,rfl⟩)
  apply le_of_eq
  apply div_eq_zero_iff.mpr
  left
  rw [Nat.cast_eq_zero,card_eq_zero]
  refine Eq.trans ?_ hf
  congr 1

theorem Weak.deep (e : Weak h φ ν) :
    ∀ᵐ x ∂(ν : Measure (State B)), Deep x := by
  have he := e.samples.mono fun _ hx => flag_initial hx
  refine ae_all_iff.mpr fun w => ?_
  filter_upwards [(e.stationary.root w.1 w.2).quasiMeasurePreserving.ae he] with x hx
  rw [root_eq] at hx
  simpa only [flag, shift, add_zero] using hx

theorem Weak.basic (e : Weak h φ ν) :
    (system B).Marked (ν : Measure _) horiz clockData ∧
    (∀ᵐ x ∂(ν : Measure _), (system B).Single x) ∧
      (∀ᵐ x ∂(ν : Measure _), (system B).FinitePlots x ⌊B⌋₊) :=
  marked (e.samples.and e.deep)

end Drawing

end Directions.BandGap.Lift.Rank

