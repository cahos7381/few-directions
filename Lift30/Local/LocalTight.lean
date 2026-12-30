module

public import Lift30.Local.LocalCentered

/-!
# Truncated increments at arbitrary diverging scales

There is no moment hypothesis on the stationary increments. The scales
may be chosen after the sample and subsequence have been fixed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

def clippedSize (g : ℤ → ℝ) (D : ℝ) (i : ℤ) : ℝ := min 1 (|g i|/D)

theorem clipped_nonneg (g : ℤ → ℝ) {D : ℝ} (hd : 0 ≤ D) (i : ℤ) :
    0 ≤ clippedSize g D i := le_min zero_le_one (div_nonneg (abs_nonneg _) hd)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {R : ℕ} {g : ℤ → ℝ}

def MeanTight (l : Filter ι) (N : ι → ℕ) (R : ℕ) (g : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in l,
    axisMean R (N n) (clippedSize g D) < ε

theorem MeanTight.comp {κ : Type*} {l' : Filter κ} {s : κ → ι}
    (h : MeanTight l N R g) (hs : Tendsto s l' l) : MeanTight l' (N ∘ s) R g := by
  intro ε hε
  obtain ⟨D,hD,he⟩ := h ε hε
  exact ⟨D,hD,hs.eventually he⟩

theorem MeanTight.clipped_zero (h : MeanTight l N R g) {D : ι → ℝ}
    (hd : Tendsto D l atTop) :
    Tendsto (fun n => axisMean R (N n) (clippedSize g (D n))) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,he⟩ := h ε hε
  filter_upwards [hd.eventually (eventually_ge_atTop B),he] with n hn hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg]
  · apply lt_of_le_of_lt _ hs
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (abs_nonneg _) hB hn)
  exact div_nonneg (Finset.sum_nonneg fun i _ => clipped_nonneg _ (hB.le.trans hn) i)
    (Nat.cast_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure StationarySize (μ : Measure Ω) (g : Ω → ℤ → ℝ) : Prop where
  measurable : ∀ i, Measurable (fun ω => g ω i)
  shift : ∀ i : ℤ, ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
    ∀ᵐ ω ∂μ, g (T ω) 0 = g ω i

variable {G : Ω → ℤ → ℝ}

theorem StationarySize.measurable_clip (h : StationarySize μ G) (H : ℕ) (i : ℤ) :
    Measurable (fun ω => clippedSize (G ω) H i) :=
  measurable_const.min ((continuous_abs.measurable.comp (h.measurable i)).div_const H)

theorem StationarySize.clip_shift (h : StationarySize μ G) (H : ℕ) (i : ℤ) :
    (∫⁻ ω, ENNReal.ofReal (clippedSize (G ω) H i) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (clippedSize (G ω) H 0) ∂μ := by
  obtain ⟨T,hT,he⟩ := h.shift i
  rw [← hT.lintegral_comp (h.measurable_clip H 0).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [he] with ω hω
  simp only [clippedSize,hω]

theorem StationarySize.clip_mean_zero [IsFiniteMeasure μ] (h : StationarySize μ G) :
    Tendsto (fun H : ℕ => ∫⁻ ω, ENNReal.ofReal (clippedSize (G ω) H 0) ∂μ) atTop (𝓝 0) := by
  have hh := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun H : ℕ => fun ω => ENNReal.ofReal (clippedSize (G ω) H 0))
    (f := fun _ => 0) (fun _ => ENNReal.ofReal 1)
    (fun H => (h.measurable_clip H 0).ennreal_ofReal)
    (fun H => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne)
    (by
      refine ae_of_all _ fun ω => ?_
      have ht := (tendsto_const_nhds (x := |G ω 0|)).div_atTop tendsto_natCast_atTop_atTop
      have hh := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).min ht)
      simpa only [clippedSize,min_eq_right zero_le_one,ENNReal.ofReal_zero] using hh)
  rwa [lintegral_zero] at hh

def StationarySize.probe [IsFiniteMeasure μ] (h : StationarySize μ G) : AverageProbe μ where
  cost := fun H ω => clippedSize (G ω) H
  measurable := h.measurable_clip
  nonneg := fun H _ i => clipped_nonneg _ (Nat.cast_nonneg H) i
  same_mean := h.clip_shift
  small := h.clip_mean_zero

theorem StationarySize.tight_subsequence [IsFiniteMeasure μ] {F : ℕ → Ω → ℤ → ℝ}
    (h : ∀ k, StationarySize μ (F k)) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ k R, MeanTight atTop (N ∘ s) R (F k ω) := by
  filter_upwards [AverageProbe.subsequence (fun k => (h k).probe) N] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_⟩
  obtain ⟨H,hH,hsmall⟩ := hbound k R ε hε
  exact ⟨H,Nat.cast_pos.mpr hH,Eventually.of_forall hsmall⟩

theorem stationary_sample_subsequence [IsFiniteMeasure μ] {F U : ℕ → Ω → ℤ → ℝ}
    (hf : ∀ k, StationaryTest μ (F k)) (hu : ∀ k, StationarySize μ (U k)) (N : ℕ → ℕ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ k R, BlockCentered atTop (N ∘ s) R (F k ω)) ∧
      (∀ k R, MeanTight atTop (N ∘ s) R (U k ω)) := by
  let P (j : ℕ) := if (Nat.unpair j).1 = 0 then (hf (Nat.unpair j).2).probe
    else (hu (Nat.unpair j).2).probe
  filter_upwards [AverageProbe.subsequence P N] with ω hω
  obtain ⟨s,hs,hbound⟩ := hω
  refine ⟨s,hs,fun k R ε hε => ?_,fun k R ε hε => ?_⟩
  · obtain ⟨H,hH,hsmall⟩ := hbound (Nat.pair 0 k) R ε hε
    simp only [P,Nat.unpair_pair,↓reduceIte] at hsmall
    exact ⟨H,hH,Eventually.of_forall hsmall⟩
  obtain ⟨H,hH,hsmall⟩ := hbound (Nat.pair 1 k) R ε hε
  simp only [P,Nat.unpair_pair,one_ne_zero,↓reduceIte] at hsmall
  exact ⟨H,Nat.cast_pos.mpr hH,Eventually.of_forall hsmall⟩

end Directions.BandGap.Lift
