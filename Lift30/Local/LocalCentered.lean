module

public import Lift30.Local.LocalFatou

/-!
# Stationary zero-mean tests satisfy simultaneous sliding cancellation

The tests can come from different measure-preserving shifts. A common
subsequence works for every radius, every test and every choice of weights
that is slowly varying on a further subsequence.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem BlockCentered.comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {N : ι → ℕ} {R : ℕ} {f : ℤ → ℝ} {s : κ → ι} (h : BlockCentered l N R f)
    (hs : Tendsto s l' l) : BlockCentered l' (N ∘ s) R f := by
  intro ε hε
  obtain ⟨H,hH,he⟩ := h ε hε
  exact ⟨H,hH,hs.eventually he⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem axisMean_integral {g : Ω → ℤ → ℝ}
    (hm : ∀ i, Measurable (fun ω => g ω i)) (hp : ∀ ω i, 0 ≤ g ω i)
    (hs : ∀ i, (∫⁻ ω, ENNReal.ofReal (g ω i) ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω 0) ∂μ)
    (R M : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (axisMean R M (g ω)) ∂μ) =
      ENNReal.ofReal (((intWindow R M).card:ℝ)/M) * ∫⁻ ω, ENNReal.ofReal (g ω 0) ∂μ := by
  have he (ω : Ω) : ENNReal.ofReal (axisMean R M (g ω)) =
      ENNReal.ofReal (1/(M:ℝ)) * ∑ i ∈ intWindow R M, ENNReal.ofReal (g ω i) := by
    rw [axisMean,div_eq_inv_mul,one_div,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hp ω i)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _
    (f := fun i ω => ENNReal.ofReal (g ω i)) (fun i _ => (hm i).ennreal_ofReal)]
  simp_rw [hs]
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem axisMean_integral_le {g : Ω → ℤ → ℝ}
    (hm : ∀ i, Measurable (fun ω => g ω i)) (hp : ∀ ω i, 0 ≤ g ω i)
    (hs : ∀ i, (∫⁻ ω, ENNReal.ofReal (g ω i) ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω 0) ∂μ)
    (R M : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (axisMean R M (g ω)) ∂μ) ≤
      ENNReal.ofReal (2*R+1) * ∫⁻ ω, ENNReal.ofReal (g ω 0) ∂μ := by
  rw [axisMean_integral hm hp hs]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rcases M.eq_zero_or_pos with h|h
  · rw [h,Nat.cast_zero,div_zero]
    positivity
  exact intWindow_ratio _ h

structure AverageProbe (μ : Measure Ω) where
  cost : ℕ → Ω → ℤ → ℝ
  measurable : ∀ H i, Measurable (fun ω => cost H ω i)
  nonneg : ∀ H ω i, 0 ≤ cost H ω i
  same_mean : ∀ H i, (∫⁻ ω, ENNReal.ofReal (cost H ω i) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (cost H ω 0) ∂μ
  small : Tendsto (fun H => ∫⁻ ω, ENNReal.ofReal (cost H ω 0) ∂μ) atTop (𝓝 0)

theorem AverageProbe.subsequence (P : ℕ → AverageProbe μ) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ (k R : ℕ) (ε : ℝ), 0 < ε → ∃ H : ℕ, 0 < H ∧
        ∀ n, axisMean R (N (s n)) ((P k).cost H ω) < ε := by
  let g (j H n : ℕ) (ω : Ω) := axisMean (Nat.unpair j).2 (N n)
    ((P (Nat.unpair j).1).cost H ω)
  have hm (j H n : ℕ) : Measurable (g j H n) :=
    (Finset.measurable_sum _ (fun i _ => (P _).measurable H i)).div_const (N n)
  have he (j : ℕ) (δ : ENNReal) (hδ : 0 < δ) : ∃ H : ℕ, 0 < H ∧
      ∀ n, (∫⁻ ω, ENNReal.ofReal (g j H n ω) ∂μ) ≤ δ := by
    let k := (Nat.unpair j).1
    let R := (Nat.unpair j).2
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2*R+1)) (P k).small
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    obtain ⟨H,hH,hsmall⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hδ)).exists
    exact ⟨H,hH,fun n => (axisMean_integral_le ((P k).measurable H)
      ((P k).nonneg H) ((P k).same_mean H) R (N n)).trans hsmall.le⟩
  filter_upwards [fatou_test_subsequence hm he] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_⟩
  simpa only [g,Nat.unpair_pair] using hbound (Nat.pair k R) ε hε

theorem forwardMean_bound {f : ℤ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C)
    (H : ℕ) (i : ℤ) : |forwardMean f H i| ≤ C := by
  rcases H.eq_zero_or_pos with h|h
  · simpa only [h,forwardMean,Nat.cast_zero,div_zero,abs_zero] using hc
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr h
  rw [forwardMean,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (g := fun _ => C) (fun _ _ => hf _))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_comm]

structure StationaryTest (μ : Measure Ω) (f : Ω → ℤ → ℝ) : Prop where
  measurable : ∀ i, Measurable (fun ω => f ω i)
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ∀ i, |f ω i| ≤ C
  shift : ∀ i : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, ∀ h : ℕ, f (T ω) h = f ω (i+h)
  centered : ∀ᵐ ω ∂μ, Tendsto (fun H => forwardMean (f ω) H 0) atTop (𝓝 0)

variable {f : Ω → ℤ → ℝ}

theorem StationaryTest.measurable_residual (h : StationaryTest μ f) (H : ℕ) (i : ℤ) :
    Measurable (fun ω => |forwardMean (f ω) H i|) :=
  continuous_abs.measurable.comp
    ((Finset.measurable_sum (Finset.range H) (fun j _ => h.measurable (i+j))).div_const H)

theorem StationaryTest.residual_shift (h : StationaryTest μ f) (H : ℕ) (i : ℤ) :
    (∫⁻ ω, ENNReal.ofReal |forwardMean (f ω) H i| ∂μ) =
    ∫⁻ ω, ENNReal.ofReal |forwardMean (f ω) H 0| ∂μ := by
  obtain ⟨T,hT,he⟩ := h.shift i
  rw [← hT.lintegral_comp (h.measurable_residual H 0).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [he] with ω hω
  simp only [forwardMean,zero_add,hω]

theorem StationaryTest.residual_mean_zero [IsFiniteMeasure μ] (h : StationaryTest μ f) :
    Tendsto (fun H => ∫⁻ ω, ENNReal.ofReal |forwardMean (f ω) H 0| ∂μ) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := h.bounded
  have hh := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun H ω => ENNReal.ofReal |forwardMean (f ω) H 0|) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal C) (fun H => (h.measurable_residual H 0).ennreal_ofReal)
    (fun H => hb.mono fun ω hω => ENNReal.ofReal_le_ofReal (forwardMean_bound hc hω H 0))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)
    (by
      filter_upwards [h.centered] with ω hω
      simpa only [abs_zero,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hω.abs)
  rwa [lintegral_zero] at hh

def StationaryTest.probe [IsFiniteMeasure μ] (h : StationaryTest μ f) : AverageProbe μ where
  cost := fun H ω i => |forwardMean (f ω) H i|
  measurable := h.measurable_residual
  nonneg := fun _ _ _ => abs_nonneg _
  same_mean := h.residual_shift
  small := h.residual_mean_zero

theorem StationaryTest.block_subsequence [IsFiniteMeasure μ] {F : ℕ → Ω → ℤ → ℝ}
    (h : ∀ k, StationaryTest μ (F k)) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ k R, BlockCentered atTop (N ∘ s) R (F k ω) := by
  filter_upwards [AverageProbe.subsequence (fun k => (h k).probe) N] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_⟩
  obtain ⟨H,hH,hsmall⟩ := hbound k R ε hε
  exact ⟨H,hH,Eventually.of_forall hsmall⟩

end Directions.BandGap.Lift
