module

public import Directions.Reduction.Mantle27Fibre
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Diagonal selection on a countable measure-dense algebra
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ}

open scoped symmDiff

omit [IsFiniteMeasure μ] in
theorem Fraction.set_nonneg (hf : Fraction μ f) (S : Set X) :
    0 ≤ ∫ x in S, f x ∂μ :=
  integral_nonneg_of_ae (ae_restrict_of_ae hf.nonneg)

theorem Fraction.set_le (hf : Fraction μ f) (S : Set X) :
    (∫ x in S, f x ∂μ) ≤ μ.real S := by
  have h := integral_mono_ae (hf.integrable.integrableOn (s := S))
    (integrable_const (1:ℝ)) (ae_restrict_of_ae (hf.valid.mono fun _ hx => hx.2))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

theorem Fraction.set_gap (hf : Fraction μ f) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    dist (∫ x in S, f x ∂μ) (∫ x in T, f x ∂μ) ≤ μ.real (S ∆ T) := by
  rw [dist_eq_norm,← integral_indicator hs,← integral_indicator ht,
    ← integral_sub (hf.integrable.indicator hs) (hf.integrable.indicator ht)]
  have hi : Integrable ((S ∆ T).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (hs.symmDiff ht)
  apply (norm_integral_le_of_norm_le hi ?_).trans
  · rw [integral_indicator (hs.symmDiff ht),setIntegral_const,smul_eq_mul,mul_one]
  filter_upwards [hf.box.bound] with x hx
  rw [Real.norm_eq_abs] at hx
  by_cases h₁ : x ∈ S <;> by_cases h₂ : x ∈ T <;>
    simp [mem_symmDiff,h₁,h₂,hx]

theorem Fraction.set_compact [IsSeparable μ] (hz : ∀ n, Fraction μ (z n)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ S : Set X, MeasurableSet S →
      CauchySeq (fun n => ∫ x in S, z (k n) x ∂μ) := by
  obtain ⟨𝒜,hc,hd⟩ := exists_countable_measureDense μ
  have : Countable 𝒜 := hc.to_subtype
  let m := fun (n : ℕ) (A : 𝒜) =>
    (⟨∫ x in A.val, z n x ∂μ,(hz n).set_nonneg _,
      ((hz n).set_le _).trans (measureReal_mono (subset_univ _))⟩ :
      Icc (0:ℝ) (μ.real univ))
  obtain ⟨p,k,hk,hlim⟩ := CompactSpace.tendsto_subseq m
  refine ⟨k,hk,?_⟩
  intro S hs
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨T,ht,htt⟩ := hd.approx S hs (measure_ne_top _ _) (ε/3) (by positivity)
  have hT := hd.measurable _ ht
  have h₀ : μ.real (S ∆ T) < ε/3 := ENNReal.toReal_lt_of_lt_ofReal htt
  have h₁ : Tendsto (fun n => ∫ x in T, z (k n) x ∂μ) atTop (𝓝 (p ⟨T,ht⟩).val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hlim ⟨T,ht⟩)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h₁.cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun i hi j hj => ?_⟩
  have h₂ := ((hz (k i)).set_gap hs hT).trans_lt h₀
  have h₃ := ((hz (k j)).set_gap hs hT).trans_lt h₀
  have h₄ := hN i hi j hj
  rw [dist_comm] at h₃
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₂ h₄) h₃).trans_eq (by ring))

end Directions.Mantle
