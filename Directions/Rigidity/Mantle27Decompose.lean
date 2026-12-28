module

public import Directions.Rigidity.Mantle27Family
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Radon–Nikodym data for the projected measures
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

/-- Real-valued Radon–Nikodym density. -/
def realDensity (ν κ : Measure ℝ) (y : ℝ) := (ν.rnDeriv κ y).toReal

theorem realDensity_measurable (ν κ : Measure ℝ) : Measurable (realDensity ν κ) :=
  (ν.measurable_rnDeriv κ).ennreal_toReal

theorem realDensity_nonneg (ν κ : Measure ℝ) : 0 ≤ᵐ[κ] realDensity ν κ :=
  ae_of_all _ fun _ => ENNReal.toReal_nonneg

variable {ν κ : Measure ℝ} [IsFiniteMeasure ν] [SigmaFinite κ]

theorem realDensity_split (ν κ : Measure ℝ) [IsFiniteMeasure ν] [SigmaFinite κ] :
    ν = κ.withDensity (fun y => ENNReal.ofReal (realDensity ν κ y)) + ν.singularPart κ := by
  have h : (fun y => ENNReal.ofReal (realDensity ν κ y)) =ᵐ[κ] ν.rnDeriv κ := by
    filter_upwards [ν.rnDeriv_lt_top κ] with y hy
    exact ENNReal.ofReal_toReal hy.ne
  rw [withDensity_congr_ae h,ν.rnDeriv_add_singularPart κ]

theorem realDensity_integral {g : ℝ → ℝ} (hg : Integrable g ν) (κ : Measure ℝ)
    [SigmaFinite κ] :
    Integrable (fun y => g y * realDensity ν κ y) κ ∧
    (∫ y, g y ∂ν) =
      (∫ y, g y * realDensity ν κ y ∂κ) + ∫ y, g y ∂ν.singularPart κ := by
  have hi := hg.mono_measure (ν.withDensity_rnDeriv_le κ)
  have hs := hg.mono_measure (ν.singularPart_le κ)
  have hm := ν.measurable_rnDeriv κ
  have hn := ν.rnDeriv_lt_top κ
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul' hm hn).mp hi).congr
      (ae_of_all _ fun y => mul_comm (realDensity ν κ y) (g y))
  have h := integral_add_measure hi hs
  rw [ν.rnDeriv_add_singularPart κ,integral_withDensity_eq_integral_toReal_smul hm hn] at h
  simp only [smul_eq_mul] at h
  rw [h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

theorem realDensity_mass (ν κ : Measure ℝ) [IsFiniteMeasure ν] [SigmaFinite κ] :
    Integrable (realDensity ν κ) κ ∧
      (∫ y, realDensity ν κ y ∂κ) + (ν.singularPart κ).real univ = ν.real univ := by
  have h := realDensity_integral (integrable_const (μ := ν) (1:ℝ)) κ
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one,eq_comm] using h

/-- A measurable null witness, used with either Lebesgue measure or its restriction
to the polynomial interval. -/
def nullWitness (ν κ : Measure ℝ) : Set ℝ :=
  (ν.mutuallySingular_singularPart κ).symm.nullSet

theorem nullWitness_measurable (ν κ : Measure ℝ) : MeasurableSet (nullWitness ν κ) :=
  (ν.mutuallySingular_singularPart κ).symm.measurableSet_nullSet

theorem nullWitness_null (ν κ : Measure ℝ) : κ (nullWitness ν κ) = 0 :=
  (ν.mutuallySingular_singularPart κ).symm.measure_nullSet

theorem nullWitness_full (ν κ : Measure ℝ) :
    ∀ᵐ y ∂ν.singularPart κ, y ∈ nullWitness ν κ := by
  rw [ae_iff]
  exact (ν.mutuallySingular_singularPart κ).symm.measure_compl_nullSet

/-- A bound on the total mass lying in any Borel null set. -/
def NullBound (ν : Measure ℝ) (ε : ℝ) : Prop :=
  ∀ N : Set ℝ, MeasurableSet N → volume N = 0 → ν.real N ≤ ε

theorem nullBound_singular {ε : ℝ} (h : NullBound ν ε) :
    (ν.singularPart volume).real univ ≤ ε := by
  have he : (univ : Set ℝ) =ᵐ[ν.singularPart volume] nullWitness ν volume := by
    filter_upwards [nullWitness_full ν volume] with y hy
    simp [hy]
  rw [measureReal_congr he]
  refine le_trans ?_ (h _ (nullWitness_measurable ν volume) (nullWitness_null ν volume))
  exact ENNReal.toReal_mono (measure_ne_top ν _) (ν.singularPart_le volume _)

theorem nullBound_interval {ε R : ℝ} (h : NullBound ν ε) (hb : ∀ᵐ y ∂ν, |y| ≤ R) :
    (ν.singularPart (intervalCap R)).real univ ≤ ε := by
  let N := nullWitness ν (intervalCap R)
  let I := Icc (-R) R
  have hn : MeasurableSet N := nullWitness_measurable ν _
  have h₀ : volume (N ∩ I) = 0 := by
    rw [← Measure.restrict_apply hn]
    exact nullWitness_null ν _
  have h₁ : ∀ᵐ y ∂ν.singularPart (intervalCap R), |y| ≤ R :=
    hb.filter_mono (Measure.absolutelyContinuous_of_le (ν.singularPart_le _)).ae_le
  have he : (univ : Set ℝ) =ᵐ[ν.singularPart (intervalCap R)] N ∩ I := by
    filter_upwards [nullWitness_full ν (intervalCap R),h₁] with y hy hy'
    exact ⟨fun _ => ⟨hy,abs_le.mp hy'⟩,fun _ => mem_univ _⟩
  rw [measureReal_congr he]
  refine le_trans ?_ (h _ (hn.inter measurableSet_Icc) h₀)
  exact ENNReal.toReal_mono (measure_ne_top ν _) (ν.singularPart_le (intervalCap R) _)

theorem projected_data {R : ℝ} (hb : ∀ᵐ y ∂ν, |y| ≤ R) :
    FieldData R (ν.real univ) (realDensity ν (intervalCap R))
      (ν.singularPart (intervalCap R)) (nullWitness ν (intervalCap R)) := by
  obtain ⟨hi,hm⟩ := realDensity_mass ν (intervalCap R)
  refine ⟨realDensity_measurable _ _,hi,nullWitness_measurable _ _,?_,
    nullWitness_full _ _,?_,hm⟩
  · rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using nullWitness_null ν (intervalCap R)
  exact hb.filter_mono (Measure.absolutelyContinuous_of_le (ν.singularPart_le _)).ae_le

end Directions.Mantle
