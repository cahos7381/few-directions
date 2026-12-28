module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rank of an atomless real probability measure is uniform
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace Directions.Rank28

def rank (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem total : μ.real univ = 1 := by simp [Measure.real]

theorem rank_mem (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : rank μ x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (μ:=μ) (subset_univ (Iic x))).trans_eq total⟩

theorem rank_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (rank μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem upper_of_compact {s : Set ℝ} {t : ℝ} (hs : MeasurableSet s) (ht : 0 ≤ t)
    (h : ∀ K ⊆ s, IsCompact K → K.Nonempty → μ.real K ≤ t) : μ.real s ≤ t := by
  have he : μ s ≤ ENNReal.ofReal t := by
    rw [hs.measure_eq_iSup_isCompact μ]
    refine iSup_le (fun K => iSup_le (fun hk => iSup_le (fun hK => ?_)))
    rcases K.eq_empty_or_nonempty with rfl|hne
    · simp
    have hh := ENNReal.ofReal_le_ofReal (h K hk hK hne)
    rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ K)] at hh
  simpa only [Measure.real,ENNReal.toReal_ofReal ht] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem rank_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    μ.real (rank μ ⁻¹' Iic t) = t := by
  have hs : MeasurableSet (rank μ ⁻¹' Iic t) := (rank_mono μ).measurable measurableSet_Iic
  apply le_antisymm
  · apply upper_of_compact hs ht.1
    intro K hk hK hn
    obtain ⟨x,hx,hx'⟩ := hK.exists_isGreatest hn
    exact (measureReal_mono (μ:=μ) (show K ⊆ Iic x from fun _ hy => hx' hy)).trans (hk hx)
  have hc : μ.real (rank μ ⁻¹' Iic t)ᶜ ≤ 1-t := by
    apply upper_of_compact hs.compl (sub_nonneg.mpr ht.2)
    intro K hk hK hn
    obtain ⟨x,hx,hx'⟩ := hK.exists_isLeast hn
    have hx'' : t ≤ rank μ x := (lt_of_not_ge (hk hx)).le
    apply (measureReal_mono (μ:=μ) (show K ⊆ Ici x from fun _ hy => hx' hy)).trans
    rw [← measureReal_congr Ioi_ae_eq_Ici,← compl_Iic,measureReal_compl measurableSet_Iic,total]
    exact sub_le_sub_left hx'' _
  rw [measureReal_compl hs,total] at hc
  linarith

end Directions.Rank28
