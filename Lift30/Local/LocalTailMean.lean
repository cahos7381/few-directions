module

public import Lift30.Local.LocalAxisShift
public import Lift30.Local.LocalEventWindow

/-! # From sample tightness to mean tightness of the occupation frequencies -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift

variable {f g : ℤ → ℝ}

theorem AxisTail.plus (hf : AxisTail f) (hg : AxisTail g) :
    AxisTail (fun i => f i+g i) := by
  intro ε hε
  obtain ⟨A,hA⟩ := hf (ε/2) (half_pos hε)
  obtain ⟨B,hB⟩ := hg (ε/2) (half_pos hε)
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with n hn hm
  apply lt_of_le_of_lt _ ((add_lt_add hn hm).trans_eq (add_halves ε))
  simp only [axisMean,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  split_ifs <;> linarith

theorem AxisTail.shifted (hf : AxisTail f) (s : ℤ) :
    AxisTail (fun i => f (i+s)) := by
  refine hf.transport (Equiv.subRight s) (C:=|s|) ?_ ?_
  · intro i
    change |i-s-i| ≤ |s|
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  intro R
  exact ⟨R,fun i hi => by simpa using hi⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A : Ω → ℤ → ℝ}

def tailEvents (A : Ω → ℤ → ℝ) (k : ℕ) (i : ℤ) : Set Ω :=
  {ω | (k:ℝ)+1 < A ω i}

omit [IsFiniteMeasure μ] [MeasurableSpace Ω] in
theorem AxisTail.events {ω : Ω} (h : AxisTail (A ω)) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => eventWindow (tailEvents A k) 1 (N k) ω) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  filter_upwards [hN.eventually hC,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C)] with k hk hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (eventWindow_nonneg ..)]
  refine lt_of_le_of_lt (axisMean_mono ?_ 1 (N k)) hk
  intro i
  by_cases hi : (k:ℝ)+1 < A ω i
  · rw [Set.indicator_of_mem (show ω ∈ tailEvents A k i from hi)]
    simp only [Pi.one_apply,ite_eq_right (by linarith : ¬ A ω i ≤ C),le_refl]
  rw [Set.indicator_of_notMem (show ω ∉ tailEvents A k i from hi)]
  split <;> norm_num

theorem axisTail_mean (hm : ∀ i, Measurable (fun ω => A ω i))
    (h : ∀ᵐ ω ∂μ, AxisTail (A ω)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      axisMean 1 n (fun i => μ.real {ω | R < A ω i}) < ε := by
  have he (k : ℕ) (i : ℤ) : MeasurableSet (tailEvents A k i) :=
    measurableSet_lt measurable_const (hm i)
  by_contra hh
  have hx (k : ℕ) : ∃ n, k+1 ≤ n ∧
      ε ≤ axisMean 1 n (fun i => μ.real (tailEvents A k i)) := by
    by_contra! hn
    exact hh ⟨(k:ℝ)+1,by positivity,eventually_atTop.mpr ⟨k+1,hn⟩⟩
  choose N hn hb using hx
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hn k)) tendsto_id
  have ht := tendsto_integral_of_dominated_convergence
    (F:=fun k => eventWindow (tailEvents A k) 1 (N k)) (f:=fun _ => 0)
    (fun _ => (3:ℝ)) (fun k => (eventWindow_measurable (he k) _ _).aestronglyMeasurable)
    (integrable_const _) (μ:=μ) (fun k => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      have hp : 0 < N k := (Nat.succ_pos _).trans_le (hn k)
      apply (axisMean_abs_bound hp 1 zero_le_one ?_).trans (by norm_num)
      intro i
      unfold Set.indicator
      split <;> norm_num) (h.mono fun ω hw => hw.events hN)
  rw [integral_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  apply hk.not_ge
  have hi (i) : Integrable ((tailEvents A k i).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const 1).indicator (he _ i)
  unfold eventWindow axisMean
  rw [integral_div,integral_finsetSum _ (f:=fun i => (tailEvents A k i).indicator
    (1 : Ω → ℝ)) (fun i _ => hi i)]
  simp only [integral_indicator_one (he k _)]
  exact hb k

end Directions.BandGap.Lift
