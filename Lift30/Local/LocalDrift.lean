module

public import Lift30.Local.LocalSubsequence

/-!
# Uniform-in-time drift inside each linear window

The maximal normalized error includes a one-rank allowance for the
second endpoint of an exchange. No convergence rate is imposed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem intWindow_nonempty (R N : ℕ) : (intWindow R N).Nonempty :=
  ⟨0,intWindow_mem.mpr (by simp; positivity)⟩

def CrossingRow.error (r : CrossingRow) (i k : ℤ) : ℝ :=
  |(i:ℝ)-r.rank i k-k*r.v i|

def CrossingRow.HasDrift (r : CrossingRow) (i : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ, M ≤ |(k:ℝ)| → r.error i k ≤ ε*|(k:ℝ)|

def CrossingRow.maxError (r : CrossingRow) (R N : ℕ) (i : ℤ) : ℝ :=
  (intWindow R N).sup' (intWindow_nonempty R N) (fun k => (r.error i k+1)/N)

def CrossingRow.spatialError (r : CrossingRow) (R N : ℕ) : ℝ :=
  (∑ i ∈ intWindow R N, r.maxError R N i)/N

theorem CrossingRow.maxError_ge (r : CrossingRow) (R N : ℕ) (i : ℤ)
    {k : ℤ} (hk : |(k:ℝ)| ≤ (R:ℝ)*N) :
    (r.error i k+1)/N ≤ r.maxError R N i :=
  Finset.le_sup' (fun k => (r.error i k+1)/N) (intWindow_mem.mpr hk)

theorem CrossingRow.maxError_nonneg (r : CrossingRow) (R N : ℕ) (i : ℤ) :
    0 ≤ r.maxError R N i := by
  obtain ⟨k,hk⟩ := intWindow_nonempty R N
  apply le_trans _ (r.maxError_ge _ _ i (intWindow_mem.mp hk))
  unfold CrossingRow.error
  positivity

theorem CrossingRow.spatialError_nonneg (r : CrossingRow) (R N : ℕ) :
    0 ≤ r.spatialError R N :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => r.maxError_nonneg _ _ _)) (Nat.cast_nonneg _)

theorem CrossingRow.error_bound (r : CrossingRow) {i : ℤ} (hv : |r.v i| ≤ 1) (k : ℤ) :
    r.error i k ≤ 2*|(k:ℝ)| := by
  have hh := r.move i k
  rw [abs_sub_comm] at hh
  apply le_trans (abs_sub _ _)
  rw [abs_mul,two_mul]
  exact add_le_add hh (mul_le_of_le_one_right (abs_nonneg _) hv)

theorem CrossingRow.maxError_bound (r : CrossingRow) {i : ℤ} (hv : |r.v i| ≤ 1)
    (R N : ℕ) : r.maxError R N i ≤ 2*R+1 := by
  apply Finset.sup'_le
  intro k hk
  by_cases hn : N = 0
  · simp only [hn,Nat.cast_zero,div_zero]
    positivity
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  apply (div_le_iff₀ hn').mpr
  have hh : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  linarith only [hh,r.error_bound hv k,intWindow_mem.mp hk]

theorem CrossingRow.HasDrift.maxError_zero {r : CrossingRow} {i : ℤ}
    (h : r.HasDrift i) (hv : |r.v i| ≤ 1) (R : ℕ) :
    Tendsto (fun N => r.maxError R N i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := (ε/2)/(R+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM,ht⟩ := h δ hd
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (2*M+1)
  filter_upwards [hsmall.eventually_lt_const (half_pos he),eventually_gt_atTop 0] with N hn hN
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (r.maxError_nonneg _ _ _)]
  obtain ⟨k,hk,hmax⟩ := Finset.exists_mem_eq_sup' (intWindow_nonempty R N)
    (fun k => (r.error i k+1)/N)
  unfold CrossingRow.maxError
  rw [hmax]
  have hδ : δ*(R+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have h₁ : r.error i k ≤ 2*M+δ*(R+1)*N := by
    rcases le_total M |(k:ℝ)| with h'|h'
    · have hh := mul_le_mul_of_nonneg_left (intWindow_mem.mp hk) hd.le
      linarith only [ht k h',hh,hM,mul_nonneg hd.le hn'.le]
    linarith only [r.error_bound hv k,h',mul_nonneg (show 0 ≤ δ*(R+1) by positivity) hn'.le]
  rw [hδ] at h₁
  rw [div_lt_iff₀ hn'] at hn ⊢
  linarith only [h₁,hn]

theorem CrossingRow.meanDrift_of_spatialError {ι : Type*} {l : Filter ι}
    {r : CrossingRow} {N : ι → ℕ}
    (h : ∀ R, Tendsto (fun i => r.spatialError R (N i)) l (𝓝 0)) : r.MeanDrift l N := by
  intro R
  exact ⟨fun i j => r.maxError R (N i) j,fun _ _ _ => r.maxError_nonneg _ _ _,
    fun _ _ _ _ hk => r.maxError_ge _ _ _ hk,h R⟩

end Directions.BandGap.Lift
