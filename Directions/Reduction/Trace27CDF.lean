module

public import Directions.Reduction.Trace27Ramp

/-!
# One-dimensional distribution functions for uniformly bounded traces
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {μ ν : Measure ℝ} {R a b : ℝ} {μs νs : ℕ → Measure ℝ}

/-- A common compact support box, expressed almost everywhere. -/
def InBox (μ : Measure ℝ) (R : ℝ) : Prop := ∀ᵐ x ∂μ, x ∈ Icc (-R) R

theorem InBox.mono (hv : InBox ν R) (h : μ ≤ ν) : InBox μ R :=
  hv.filter_mono (ae_mono h)

theorem InBox.plus (h : InBox μ R) (h' : InBox ν R) : InBox (μ + ν) R :=
  ae_add_measure_iff.mpr ⟨h, h'⟩

theorem InBox.restrict (h : InBox μ R) (s : Set ℝ) : InBox (μ.restrict s) R :=
  h.mono Measure.restrict_le_self

theorem InBox.coord [IsFiniteMeasure μ] (h : InBox μ R) :
    Integrable (fun x : ℝ => x) μ :=
  (integrable_const (μ := μ) R).mono' continuous_id.aestronglyMeasurable
    (Filter.Eventually.mono h fun _ hx => by simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hx)

/-- No probability normalization is performed. -/
def lineCDF (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)

theorem lineCDF_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (lineCDF μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem lineCDF_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    0 ≤ lineCDF μ x ∧ lineCDF μ x ≤ mass μ :=
  ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩

theorem lineCDF_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : ℝ) :
    lineCDF (μ + ν) x = lineCDF μ x + lineCDF ν x := measureReal_add_apply

theorem lineCDF_below (h : InBox μ R) (hx : a < -R) : lineCDF μ a = 0 := by
  have he : Iic a =ᵐ[μ] ∅ := by
    filter_upwards [h] with x hh
    exact iff_false_intro (not_le.mpr (hx.trans_le hh.1))
  exact (measureReal_congr he).trans measureReal_empty

theorem lineCDF_above (h : InBox μ R) (hx : R ≤ b) : lineCDF μ b = mass μ := by
  apply measureReal_congr
  filter_upwards [h] with x hh
  exact iff_true_intro (hh.2.trans hx)

theorem lineCDF_Ioc [IsFiniteMeasure μ] (hab : a ≤ b) :
    μ.real (Ioc a b) = lineCDF μ b - lineCDF μ a := by
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic]
  rfl

theorem lineCDF_Ioc_max (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) :
    μ.real (Ioc a b) = max (lineCDF μ b - lineCDF μ a) 0 := by
  rcases le_total a b with h|h
  · rw [lineCDF_Ioc h, max_eq_left (sub_nonneg.mpr (lineCDF_mono μ h))]
  · rw [Ioc_eq_empty_of_le h, measureReal_empty, max_eq_right (sub_nonpos.mpr (lineCDF_mono μ h))]

theorem lineCDF_cont (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (lineCDF μ) := by
  have he (b : ℝ) : lineCDF μ b =
      (∫ _ : ℝ in (0 : ℝ)..b, (1 : ℝ) ∂μ) + lineCDF μ 0 := by
    rcases le_total 0 b with h|h
    · rw [intervalIntegral.integral_of_le h, setIntegral_const, smul_eq_mul, mul_one,
        lineCDF_Ioc h, sub_add_cancel]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h,
        setIntegral_const, smul_eq_mul, mul_one, lineCDF_Ioc h]
      ring
  rw [funext he]
  exact ((integrable_const (μ := μ) (1 : ℝ)).continuous_primitive _).add continuous_const

theorem lineCDF_le [IsFiniteMeasure ν] (h : μ ≤ ν) (x : ℝ) : lineCDF μ x ≤ lineCDF ν x :=
  ENNReal.toReal_mono (by finiteness) (h _)

theorem lineCDF_incr [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (hab : a ≤ b) :
    lineCDF μ b - lineCDF μ a ≤ lineCDF ν b - lineCDF ν a := by
  rw [← lineCDF_Ioc hab, ← lineCDF_Ioc hab]
  exact ENNReal.toReal_mono (by finiteness) (h _)

theorem ext_lineCDF [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, lineCDF μ x = lineCDF ν x) : μ = ν := by
  apply Measure.ext_of_Iic
  intro x
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (h x)

def WeakCDF (μs : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ x, Tendsto (fun j => lineCDF (μs j) x) atTop (𝓝 (lineCDF μ x))

theorem WeakCDF.plus [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [∀ j, IsFiniteMeasure (μs j)] [∀ j, IsFiniteMeasure (νs j)]
    (h : WeakCDF μs μ) (h' : WeakCDF νs ν) :
    WeakCDF (fun j => μs j + νs j) (μ + ν) := by
  intro x
  simp_rw [lineCDF_add]
  exact (h x).add (h' x)

theorem WeakCDF.total (h : WeakCDF μs μ) (hR : InBox μ R) (hb : ∀ j, InBox (μs j) R) :
    Tendsto (fun j => mass (μs j)) atTop (𝓝 (mass μ)) := by
  have hh := h R
  rw [lineCDF_above hR le_rfl] at hh
  exact hh.congr' (Eventually.of_forall fun j => lineCDF_above (hb j) le_rfl)

theorem WeakCDF.subseq (h : WeakCDF μs μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakCDF (μs ∘ φ) μ :=
  fun x => (h x).comp hφ.tendsto_atTop

theorem WeakCDF.restrict_Ioc [IsFiniteMeasure μ] [∀ j, IsFiniteMeasure (μs j)]
    (h : WeakCDF μs μ) (a b : ℝ) :
    WeakCDF (fun j => (μs j).restrict (Ioc a b)) (μ.restrict (Ioc a b)) := by
  intro x
  have he (ν : Measure ℝ) [IsFiniteMeasure ν] :
      lineCDF (ν.restrict (Ioc a b)) x = max (lineCDF ν (min b x) - lineCDF ν a) 0 := by
    rw [lineCDF, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
      lineCDF_Ioc_max]
  simp_rw [he]
  exact ((h _).sub (h _)).max tendsto_const_nhds

theorem WeakCDF.restrict_Ioo [IsFiniteMeasure μ] [∀ j, IsFiniteMeasure (μs j)]
    [NullSingletonClass μ] [∀ j, NullSingletonClass (μs j)] (h : WeakCDF μs μ) (a b : ℝ) :
    WeakCDF (fun j => (μs j).restrict (Ioo a b)) (μ.restrict (Ioo a b)) := by
  simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h.restrict_Ioc a b

end Trace
end Directions
