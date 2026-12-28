module

public import Directions.Reduction.Trace27Extract

/-!
# Distance energy as the integral of the mass of pairs separated by a cut
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {μ ν : Measure ℝ} {R x y : ℝ} {μs νs : ℕ → Measure ℝ}

/-- A cut u separates x and y if exactly one of them is at most u. -/
def cutGate (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  (Ico p.1 p.2).indicator 1 u + (Ico p.2 p.1).indicator 1 u

theorem gate_integrable (M : Measure (ℝ × ℝ)) (σ : Measure ℝ)
    [IsFiniteMeasure M] [IsFiniteMeasure σ] :
    Integrable (Function.uncurry cutGate) (M.prod σ) := by
  have hc : Integrable (1 : (ℝ × ℝ) × ℝ → ℝ) (M.prod σ) := integrable_const _
  have hu : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ico z.1.1 z.1.2} :=
    (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  have hv : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.2 ∈ Ico z.1.2 z.1.1} :=
    (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  exact (hc.indicator hu).add (hc.indicator hv)

theorem gate_length (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) :
    (∫ u in Icc (-R) R, cutGate (x,y) u) = |x - y| := by
  have hi : Integrable (1 : ℝ → ℝ) (volume.restrict (Icc (-R) R)) := integrable_const _
  have hxy : Ico x y ⊆ Icc (-R) R := Ico_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2)
  have hyx : Ico y x ⊆ Icc (-R) R := Ico_subset_Icc_self.trans (Icc_subset_Icc hy.1 hx.2)
  unfold cutGate
  rw [MeasureTheory.integral_add (hi.indicator measurableSet_Ico) (hi.indicator measurableSet_Ico),
    integral_indicator_one measurableSet_Ico, integral_indicator_one measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico, measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr hxy, inter_eq_left.mpr hyx, Real.volume_real_Ico, Real.volume_real_Ico]
  rcases le_total x y with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

def cutMass (μ ν : Measure ℝ) (u : ℝ) : ℝ :=
  lineCDF μ u * (mass ν - lineCDF ν u) + (mass μ - lineCDF μ u) * lineCDF ν u

theorem gate_mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : ℝ) :
    (∫ p, cutGate p u ∂μ.prod ν) = cutMass μ ν u := by
  have hi : Integrable (1 : ℝ × ℝ → ℝ) (μ.prod ν) := integrable_const _
  have he : (fun p => cutGate p u) = fun p =>
      (Iic u ×ˢ Ioi u).indicator (1 : ℝ × ℝ → ℝ) p +
      (Ioi u ×ˢ Iic u).indicator (1 : ℝ × ℝ → ℝ) p := by
    ext p
    simp only [cutGate, indicator_apply, mem_Ico, mem_prod, mem_Iic, mem_Ioi, Pi.one_apply, and_comm]
  rw [he, MeasureTheory.integral_add (hi.indicator (measurableSet_Iic.prod measurableSet_Ioi))
      (hi.indicator (measurableSet_Ioi.prod measurableSet_Iic)),
    integral_indicator_one (measurableSet_Iic.prod measurableSet_Ioi),
    integral_indicator_one (measurableSet_Ioi.prod measurableSet_Iic),
    measureReal_prod_prod, measureReal_prod_prod, ← compl_Iic,
    measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic]
  rfl

theorem energy_cuts [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hu : InBox μ R) (hv : InBox ν R) :
    energy μ ν = ∫ u in Icc (-R) R, cutMass μ ν u := by
  let σ := volume.restrict (Icc (-R) R)
  let F := fun p : ℝ × ℝ => ∫ u, cutGate p u ∂σ
  have hi := gate_integrable (μ.prod ν) σ
  have he : F =ᵐ[μ.prod ν] (fun p => |p.1 - p.2|) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
      Measure.quasiMeasurePreserving_snd.ae hv] with p hp hq
    exact gate_length hp hq
  have hi' : Integrable F (μ.prod ν) := hi.integral_prod_left
  have hd : energy μ ν = ∫ p, |p.1 - p.2| ∂μ.prod ν := (integral_prod _ (hi'.congr he)).symm
  rw [hd, ← integral_congr_ae he]
  change (∫ p, ∫ u, cutGate p u ∂σ ∂μ.prod ν) = _
  rw [integral_integral_swap hi]
  simp_rw [gate_mass]
  rfl


theorem cutMass_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : ℝ) :
    ‖cutMass μ ν x‖ ≤ 2 * (mass μ * mass ν) := by
  obtain ⟨a, b⟩ := lineCDF_bounds μ x
  obtain ⟨c, d⟩ := lineCDF_bounds ν x
  have h₁ := mul_le_mul b (sub_le_self _ c) (sub_nonneg.mpr d) (mass_pos μ)
  have h₂ := mul_le_mul (sub_le_self _ a) d c (mass_pos μ)
  have h₃ : 0 ≤ cutMass μ ν x := add_nonneg (mul_nonneg a (sub_nonneg.mpr d))
    (mul_nonneg (sub_nonneg.mpr b) c)
  rw [Real.norm_eq_abs, abs_of_nonneg h₃, two_mul]
  exact add_le_add h₁ h₂

theorem cutMass_measurable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measurable (cutMass μ ν) := by
  have hm := (lineCDF_mono μ).measurable
  have hn := (lineCDF_mono ν).measurable
  exact (hm.mul (measurable_const.sub hn)).add ((measurable_const.sub hm).mul hn)

theorem WeakCDF.energy_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [∀ j, IsFiniteMeasure (μs j)] [∀ j, IsFiniteMeasure (νs j)]
    (hu : WeakCDF μs μ) (hv : WeakCDF νs ν)
    (hμ : InBox μ R) (hν : InBox ν R)
    (hb : ∀ j, InBox (μs j) R) (hc : ∀ j, InBox (νs j) R) :
    Tendsto (fun j => energy (μs j) (νs j)) atTop (𝓝 (energy μ ν)) := by
  have hm := hu.total hμ hb
  have hn := hv.total hν hc
  obtain ⟨M, hM⟩ := hm.bddAbove_range
  obtain ⟨N, hN⟩ := hn.bddAbove_range
  have hM' (j : ℕ) : mass (μs j) ≤ M := hM (mem_range_self j)
  have hN' (j : ℕ) : mass (νs j) ≤ N := hN (mem_range_self j)
  have he (j : ℕ) := energy_cuts (hb j) (hc j)
  simp_rw [he, energy_cuts hμ hν]
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 * (M*N))
    (fun j => (cutMass_measurable _ _).aestronglyMeasurable) (integrable_const _)
  · intro j
    apply ae_of_all
    intro x
    exact (cutMass_bound _ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hM' j) (hN' j) (mass_pos _) ((mass_pos _).trans (hM' j))) (by norm_num))
  · apply ae_of_all
    intro x
    exact ((hu x).mul (hn.sub (hv x))).add ((hm.sub (hu x)).mul (hv x))

end Trace
end Directions
