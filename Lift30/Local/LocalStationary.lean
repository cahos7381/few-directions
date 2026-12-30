module

public import Lift30.Local.LocalDrift

/-!
# Stationary rows have vanishing mean drift along a deterministic subsequence

No ergodicity assumption is used. The shift only needs to preserve the
probability measure and transport the root velocity and rank increments.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : Ω → CrossingRow}

structure StationaryRow (μ : Measure Ω) (r : Ω → CrossingRow) : Prop where
  velocity : ∀ i, Measurable (fun ω => (r ω).v i)
  ranks : ∀ i k, Measurable (fun ω => ((r ω).rank i k : ℝ))
  speed : ∀ᵐ ω ∂μ, |(r ω).v 0| ≤ 1
  drift : ∀ᵐ ω ∂μ, (r ω).HasDrift 0
  shift : ∀ i : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, (r (T ω)).v 0 = (r ω).v i ∧
      ∀ k : ℤ, (r (T ω)).rank 0 k = (r ω).rank i k-i

theorem StationaryRow.measurable_maxError (h : StationaryRow μ r) (R N : ℕ) (i : ℤ) :
    Measurable (fun ω => (r ω).maxError R N i) := by
  let f (k : ℤ) (ω : Ω) := ((r ω).error i k+1)/N
  have hf (k : ℤ) : Measurable (f k) :=
    ((continuous_abs.measurable.comp
      ((measurable_const.sub (h.ranks i k)).sub ((h.velocity i).const_mul k))).add_const 1).div_const N
  have hh := Finset.measurable_sup' (intWindow_nonempty R N) (f := f) (fun k _ => hf k)
  have he : (intWindow R N).sup' (intWindow_nonempty R N) f =
      (fun ω => (r ω).maxError R N i) := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rwa [he] at hh

theorem StationaryRow.measurable_spatialError (h : StationaryRow μ r) (R N : ℕ) :
    Measurable (fun ω => (r ω).spatialError R N) :=
  (Finset.measurable_sum _ (fun i _ => h.measurable_maxError R N i)).div_const N

theorem StationaryRow.maxError_integral (h : StationaryRow μ r) (R N : ℕ) (i : ℤ) :
    (∫⁻ ω, ENNReal.ofReal ((r ω).maxError R N i) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal ((r ω).maxError R N 0) ∂μ := by
  obtain ⟨T,hT,he⟩ := h.shift i
  rw [← hT.lintegral_comp (h.measurable_maxError R N 0).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [he] with ω hω
  have hh (k : ℤ) : (r (T ω)).error 0 k = (r ω).error i k := by
    rw [CrossingRow.error,CrossingRow.error,hω.1,hω.2,Int.cast_zero,Int.cast_sub]
    congr 1
    ring
  simp only [CrossingRow.maxError,hh]

theorem StationaryRow.maxError_mean_zero [IsFiniteMeasure μ]
    (h : StationaryRow μ r) (R : ℕ) :
    Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal ((r ω).maxError R N 0) ∂μ) atTop (𝓝 0) := by
  have hh := tendsto_lintegral_of_dominated_convergence
    (F := fun N ω => ENNReal.ofReal ((r ω).maxError R N 0))
    (μ := μ) (f := fun _ => 0) (fun _ => ENNReal.ofReal (2*R+1))
    (fun n => (h.measurable_maxError R n 0).ennreal_ofReal)
    (fun n => h.speed.mono fun ω hω => ENNReal.ofReal_le_ofReal ((r ω).maxError_bound hω R n))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)
    (by
      filter_upwards [h.speed,h.drift] with ω hv hd
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hd.maxError_zero hv R))
  rwa [lintegral_zero] at hh

theorem StationaryRow.spatialError_mean (h : StationaryRow μ r) (R : ℕ) {N : ℕ} (hn : 0 < N) :
    (∫⁻ ω, ENNReal.ofReal ((r ω).spatialError R N) ∂μ) =
    ENNReal.ofReal (((intWindow R N).card:ℝ)/N) *
      ∫⁻ ω, ENNReal.ofReal ((r ω).maxError R N 0) ∂μ := by
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have he (ω : Ω) : ENNReal.ofReal ((r ω).spatialError R N) =
      ENNReal.ofReal (1/(N:ℝ)) *
        ∑ i ∈ intWindow R N, ENNReal.ofReal ((r ω).maxError R N i) := by
    rw [CrossingRow.spatialError,div_eq_inv_mul,one_div,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => (r ω).maxError_nonneg _ _ _)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _
    (f := fun i ω => ENNReal.ofReal ((r ω).maxError R N i))
    (fun i _ => (h.measurable_maxError R N i).ennreal_ofReal)]
  simp_rw [h.maxError_integral R N]
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem StationaryRow.spatialError_mean_zero [IsFiniteMeasure μ]
    (h : StationaryRow μ r) (R : ℕ) :
    Tendsto (fun N => ∫⁻ ω, ENNReal.ofReal ((r ω).spatialError R N) ∂μ) atTop (𝓝 0) := by
  have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2*R+1)) (h.maxError_mean_zero R)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.spatialError_mean R hn]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (intWindow_ratio R hn)) _

theorem StationaryRow.meanDrift_subsequence [IsFiniteMeasure μ] (h : StationaryRow μ r) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ n, 0 < N n) ∧
      ∀ᵐ ω ∂μ, (r ω).MeanDrift atTop N := by
  obtain ⟨N,hN,hn,he⟩ := countable_error_subsequence
    (f := fun R n ω => (r ω).spatialError R n)
    h.measurable_spatialError (fun R n ω => (r ω).spatialError_nonneg _ _)
    h.spatialError_mean_zero
  exact ⟨N,hN,hn,he.mono (fun _ hω => CrossingRow.meanDrift_of_spatialError hω)⟩

end Directions.BandGap.Lift
