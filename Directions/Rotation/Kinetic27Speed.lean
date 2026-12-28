module

public import Directions.Rotation.Kinetic27Primitive

/-!
# An upper speed from a countable family of scalar probes
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology

variable {ι : Type*} [Countable ι] [Nonempty ι] {σ : Measure ℝ} [IsFiniteMeasure σ]
    {C : ℝ} {f : ι → ℝ → ℝ} {D : ℝ → ℝ → ℝ}

/-- It is enough to know all the scalar increments to bound the distance.
A maximum need not be attained. -/
def Norming (f : ι → ℝ → ℝ) (D : ℝ → ℝ → ℝ) : Prop :=
  ∀ s t M : ℝ, s ≤ t → (∀ i, |f i t - f i s| ≤ M) → D s t ≤ M

def topSpeed (f : ι → ℝ → ℝ) (x : ℝ) := ⨆ i, |deriv (f i) x|

omit [Nonempty ι] in
theorem topSpeed_meas (f : ι → ℝ → ℝ) : Measurable (topSpeed f) :=
  Measurable.iSup fun i => (show Continuous (fun x : ℝ => |x|) by fun_prop).measurable.comp
    (measurable_deriv (f i))

theorem topSpeed_bounds (ha : σ ≪ volume) (hf : ∀ i, Controlled σ C (f i)) :
    ∀ᵐ x : ℝ, 0 ≤ topSpeed f x ∧ topSpeed f x ≤ C*lineDensity σ x ∧
      ∀ i, |deriv (f i) x| ≤ topSpeed f x := by
  filter_upwards [ae_all_iff.mpr fun i => (hf i).deriv_ae ha] with x hx
  have hb : BddAbove (range (fun i => |deriv (f i) x|)) := by
    exact ⟨C*lineDensity σ x,by rintro _ ⟨i,rfl⟩; exact hx i⟩
  have hu (i : ι) : |deriv (f i) x| ≤ topSpeed f x := le_ciSup hb i
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact ⟨(abs_nonneg _).trans (hu i),ciSup_le hx,hu⟩

theorem metric_primitive (ha : σ ≪ volume) (hf : ∀ i, Controlled σ C (f i))
    (hd : Norming f D) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν ≪ volume ∧
      (∀ s t : ℝ, s ≤ t → D s t ≤ lineCDF ν t - lineCDF ν s) ∧
      ∀ᵐ x : ℝ, DensityAt ν x (topSpeed f x) := by
  have hb := topSpeed_bounds ha hf
  have hi : Integrable (topSpeed f) volume := by
    apply ((density_integrable σ).const_mul C).mono' (topSpeed_meas f).aestronglyMeasurable
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2.1
  obtain ⟨ν,hν,hv,he,hu⟩ := primitive_exists (topSpeed_meas _) hi (hb.mono fun _ h => h.1)
  refine ⟨ν,hν,hv,?_,hu⟩
  intro s t hst
  apply hd _ _ _ hst
  intro i
  rw [← he _ _ hst,← (hf i).integral_deriv ha hst]
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le
    (hi.integrableOn (s := Ioc s t))
    (ae_restrict_of_ae (hb.mono fun x h => (show ‖deriv (f i) x‖ ≤ topSpeed f x by
      rw [Real.norm_eq_abs]; exact h.2.2 i)))

end Directions.Kinetic
