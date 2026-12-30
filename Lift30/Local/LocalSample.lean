module

public import Lift30.Local.LocalGrid
public import Lift30.Local.LocalTight
/-!
# Simultaneously extracting centered row, centered grid and tight increment estimates

For a column-dependent centering it suffices to control the root column
and to have measure-preserving transports to all other columns. The
subsequence can be chosen before all sample-dependent scales and weights.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure WindowCost (μ : Measure Ω) where
  cost : ℕ → ℕ → ℕ → Ω → ℝ
  measurable : ∀ R H M, Measurable (cost R H M)
  small : ∀ (R : ℕ) (δ : ENNReal), 0 < δ → ∃ H : ℕ, 0 < H ∧
    ∀ M, (∫⁻ ω, ENNReal.ofReal (cost R H M ω) ∂μ) ≤ δ

def AverageProbe.window (P : AverageProbe μ) : WindowCost μ where
  cost := fun R H M ω => axisMean R M (P.cost H ω)
  measurable := fun R H M =>
    (Finset.measurable_sum _ (fun i _ => P.measurable H i)).div_const M
  small := by
    intro R δ hδ
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2*R+1)) P.small
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    obtain ⟨H,hH,hsmall⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hδ)).exists
    exact ⟨H,hH,fun M => (axisMean_integral_le (P.measurable H)
      (P.nonneg H) (P.same_mean H) R M).trans hsmall.le⟩

theorem WindowCost.subsequence (P : ℕ → WindowCost μ) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ (k R : ℕ) (ε : ℝ), 0 < ε → ∃ H : ℕ, 0 < H ∧
        ∀ n, (P k).cost R H (N (s n)) ω < ε := by
  let f (j H n : ℕ) := (P (Nat.unpair j).1).cost (Nat.unpair j).2 H (N n)
  have hm (j H n : ℕ) : Measurable (f j H n) := (P _).measurable _ _ _
  have he (j : ℕ) (δ : ENNReal) (hδ : 0 < δ) : ∃ H : ℕ, 0 < H ∧
      ∀ n, (∫⁻ ω, ENNReal.ofReal (f j H n ω) ∂μ) ≤ δ := by
    obtain ⟨H,hH,hsmall⟩ := (P (Nat.unpair j).1).small (Nat.unpair j).2 δ hδ
    exact ⟨H,hH,fun n => hsmall (N n)⟩
  filter_upwards [fatou_test_subsequence hm he] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_⟩
  simpa only [f,Nat.unpair_pair] using hbound (Nat.pair k R) ε hε

structure StationaryGrid (μ : Measure Ω) (f : Ω → ℤ → ℤ → ℝ) : Prop where
  measurable : ∀ i j, Measurable (fun ω => f ω i j)
  root : StationaryTest μ (fun ω i => f ω i 0)
  shift : ∀ j : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, ∀ i, f (T ω) i 0 = f ω i j

variable {f : Ω → ℤ → ℤ → ℝ}

def columnResidual (f : Ω → ℤ → ℤ → ℝ) (R H M : ℕ) (ω : Ω) (j : ℤ) : ℝ :=
  axisMean R M (fun i => |gridForward (f ω) H i j|)

omit [MeasurableSpace Ω] in
theorem columnResidual_nonneg (f : Ω → ℤ → ℤ → ℝ) (R H M : ℕ) (ω : Ω) (j : ℤ) :
    0 ≤ columnResidual f R H M ω j :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)

theorem StationaryGrid.measurable_column (h : StationaryGrid μ f) (R H M : ℕ) (j : ℤ) :
    Measurable (fun ω => columnResidual f R H M ω j) :=
  (Finset.measurable_sum _ (fun i _ => continuous_abs.measurable.comp
    ((Finset.measurable_sum (Finset.range H) (fun k _ => h.measurable (i+k) j)).div_const H))).div_const M

theorem StationaryGrid.column_shift (h : StationaryGrid μ f) (R H M : ℕ) (j : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (columnResidual f R H M ω j) ∂μ) =
    ∫⁻ ω, ENNReal.ofReal (columnResidual f R H M ω 0) ∂μ := by
  obtain ⟨T,hT,he⟩ := h.shift j
  rw [← hT.lintegral_comp (h.measurable_column R H M 0).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [he] with ω hω
  simp only [columnResidual,gridForward,forwardMean,hω]

def StationaryGrid.window [IsFiniteMeasure μ] (h : StationaryGrid μ f) : WindowCost μ where
  cost := fun R H M ω => axisMean R M (columnResidual f R H M ω)
  measurable := fun R H M =>
    (Finset.measurable_sum _ (fun j _ => h.measurable_column R H M j)).div_const M
  small := by
    intro R δ hδ
    let C := ENNReal.ofReal (2*R+1)
    have hc : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have ht := ENNReal.Tendsto.const_mul (a := C*C) h.root.residual_mean_zero
      (Or.inr (ENNReal.mul_ne_top hc hc))
    rw [mul_zero] at ht
    obtain ⟨H,hH,hsmall⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hδ)).exists
    refine ⟨H,hH,fun M => ?_⟩
    apply le_trans (axisMean_integral_le (h.measurable_column R H M)
      (columnResidual_nonneg f R H M) (h.column_shift R H M) R M)
    rw [mul_assoc] at hsmall
    apply le_trans _ hsmall.le
    exact mul_le_mul_right (axisMean_integral_le (h.root.measurable_residual H)
      (fun _ _ => abs_nonneg _) (h.root.residual_shift H) R M) _

theorem simultaneous_sample_subsequence [IsFiniteMeasure μ]
    {F U : ℕ → Ω → ℤ → ℝ} {G : ℕ → Ω → ℤ → ℤ → ℝ}
    (hf : ∀ k, StationaryTest μ (F k)) (hu : ∀ k, StationarySize μ (U k))
    (hg : ∀ k, StationaryGrid μ (G k)) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ k R, BlockCentered atTop (N ∘ s) R (F k ω)) ∧
      (∀ k R, MeanTight atTop (N ∘ s) R (U k ω)) ∧
      (∀ k R, GridCentered atTop (N ∘ s) R (G k ω)) := by
  let P (j : ℕ) := if (Nat.unpair j).1 = 0 then (hf (Nat.unpair j).2).probe.window
    else if (Nat.unpair j).1 = 1 then (hu (Nat.unpair j).2).probe.window
    else (hg (Nat.unpair j).2).window
  filter_upwards [WindowCost.subsequence P N] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_,fun k R ε hε => ?_,fun k R ε hε => ?_⟩
  · obtain ⟨H,hH,hsmall⟩ := hbound (Nat.pair 0 k) R ε hε
    simp only [P,Nat.unpair_pair,↓reduceIte] at hsmall
    exact ⟨H,hH,Eventually.of_forall hsmall⟩
  · obtain ⟨H,hH,hsmall⟩ := hbound (Nat.pair 1 k) R ε hε
    simp only [P,Nat.unpair_pair,one_ne_zero,↓reduceIte] at hsmall
    exact ⟨H,Nat.cast_pos.mpr hH,Eventually.of_forall hsmall⟩
  obtain ⟨H,hH,hsmall⟩ := hbound (Nat.pair 2 k) R ε hε
  simp only [P,Nat.unpair_pair,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,
    ↓reduceIte] at hsmall
  refine ⟨H,hH,Eventually.of_forall fun n => ?_⟩
  rw [squareMean_flip,squareMean_axis]
  exact hsmall n

end Directions.BandGap.Lift
