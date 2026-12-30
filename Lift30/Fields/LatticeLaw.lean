/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeSpeeds

public import Lift30.Fields.LatticePlace

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Empirical weak limits imply the speed and local-window estimates
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace Directions.LatticeGap

variable {E : Type*} [MeasurableSpace E]

def rankLaw (f : ℤ → E) (r : ℕ) : ProbabilityMeasure E :=
  ⟨((ranks r).card : ℝ≥0∞)⁻¹ • ∑ i ∈ ranks r, Measure.dirac (f i), ⟨by
    rw [_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩⟩

theorem rankLaw_card (f : ℤ → E) (r : ℕ) (s : Set E) (hs : MeasurableSet s) :
    ((rankLaw f r : Measure E) s).toReal =
      (((ranks r).filter fun i => f i ∈ s).card : ℝ) / (ranks r).card := by
  change ((((ranks r).card : ℝ≥0∞)⁻¹ • ∑ i ∈ ranks r, Measure.dirac (f i)) s).toReal = _
  rw [_root_.smul_apply,_root_.sum_apply,smul_eq_mul]
  have he : ∑ i ∈ ranks r, Measure.dirac (f i) s =
      (((ranks r).filter fun i => f i ∈ s).card : ℝ≥0∞) := by
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : f i ∈ s <;> simp [Measure.dirac_apply' _ hs,hi]
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]

variable [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {f : ℤ → E} {μ : ProbabilityMeasure E}

theorem closed_card (h : Tendsto (rankLaw f) atTop (𝓝 μ)) (q : ℕ)
    {s : Set E} (hs : IsClosed s) (hm : (μ : Measure E) s < ((q+1:ℕ) : ℝ≥0∞)⁻¹) :
    ∀ᶠ r in atTop, q*((ranks r).filter fun i => f i ∈ s).card ≤ (ranks r).card := by
  have hl := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hs).trans_lt hm
  filter_upwards [eventually_lt_of_limsup_lt hl] with r hr
  have hx := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by simp)).mpr hr
  rw [rankLaw_card f r s hs.measurableSet,ENNReal.toReal_inv,ENNReal.toReal_natCast,← one_div,
    div_lt_div_iff₀ (by rw [ranks_card]; positivity) (by positivity),one_mul,mul_comm] at hx
  have hw : (q+1)*((ranks r).filter fun i => f i ∈ s).card < (ranks r).card :=
    by exact_mod_cast hx
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hw.le

theorem tight_of_rankLaw (h : Tendsto (rankLaw f) atTop (𝓝 μ))
    {g : E → ℝ} (hg : Continuous g) : Tight ranks (fun i => g (f i)) := by
  intro q
  let s (n : ℕ) := {x : E | (n:ℝ) ≤ g x}
  have hs (n : ℕ) : IsClosed (s n) := isClosed_le continuous_const hg
  have ha : Antitone s := by
    intro m n hmn x hx
    change (n:ℝ) ≤ g x at hx
    change (m:ℝ) ≤ g x
    exact le_trans (Nat.cast_le.mpr hmn) hx
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure E)) (s:=s)
    (fun n => (hs n).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  have he : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (g x)
    exact hn.not_ge (Set.mem_iInter.mp hx n)
  rw [he,measure_empty] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const
    (show (0:ℝ≥0∞) < ((q+1:ℕ) : ℝ≥0∞)⁻¹ by simp)).exists
  refine ⟨n,?_⟩
  filter_upwards [closed_card h q (hs n) hn] with r hr
  apply le_trans _ hr
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hh.le⟩

theorem diffuse_of_rankLaw {v : ℤ → ℝ} {ν : ProbabilityMeasure ℝ}
    [NullSingletonClass (ν : Measure ℝ)] (h : Tendsto (rankLaw v) atTop (𝓝 ν)) :
    Diffuse v := by
  intro x q
  obtain ⟨U,hx,ho,hu⟩ := Set.exists_isOpen_lt_of_lt (μ := (ν : Measure ℝ)) {x}
    (((q+1:ℕ) : ℝ≥0∞)⁻¹) (by simp)
  obtain ⟨ε,hε,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (ho.mem_nhds (Set.singleton_subset_iff.mp hx))
  refine ⟨ε,hε,?_⟩
  filter_upwards [closed_card h q isClosed_closedBall ((measure_mono hb).trans_lt hu)] with r hr
  apply le_trans _ hr
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,mem_closedBall.mpr (by rw [Real.dist_eq]; exact hh.le)⟩

end Directions.LatticeGap
