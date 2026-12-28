module

public import Directions.Reduction.Trace27Strip

/-!
# Internal direction pairs in an ordinary strip
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {μ : Measure ℝ} {s b h D K : ℝ}
variable {X : Set ℝ}

theorem controlled_fibers {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {A : Set α} {U : Set (α × α)} {C : ℝ}
    (ha : MeasurableSet A) (hu : MeasurableSet U) (hc : 0 ≤ C)
    (hf : ∀ p ∈ A, ν.real (Prod.mk p ⁻¹' ((A ×ˢ A) ∩ U)) ≤ C) :
    (ν.prod ν).real ((A ×ˢ A) ∩ U) ≤ ν.real A * C := by
  have hh : (ν.prod ν) ((A ×ˢ A) ∩ U) ≤ ENNReal.ofReal C * ν A := by
    rw [Measure.prod_apply ((ha.prod ha).inter hu),
      ← Measure.restrict_apply_univ A, ← lintegral_const, ← lintegral_indicator ha]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp]
      have h₁ := ENNReal.ofReal_le_ofReal (hf p hp)
      rw [Measure.real, ENNReal.ofReal_toReal (by finiteness)] at h₁
      exact h₁
    · rw [indicator_of_notMem hp]
      have : Prod.mk p ⁻¹' ((A ×ˢ A) ∩ U) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun q hq => hp hq.1.1
      simp [this]
  have ht := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_comm] at ht
  exact ht

theorem ordinary_internal [IsFiniteMeasure ρ] (ho : OrdinarySlice ρ s b μ)
    (hm : 0 < mass μ) (hx : Horizon X) (hk : 0 < K) (hd : 0 < D)
    (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (ρ.prod ρ).real ((band s b h X ×ˢ band s b h X) ∩ stripDirections s (K*h)) ≤
        ρ.real (band s b h X) * ((4*K*D*mass μ)*(2*h)) := by
  have ht : DensityAt (projected ρ s univ) b (mass μ) := ho _ (Or.inl rfl)
  filter_upwards [density_uniform ht (show 0 < 2*K*D by positivity)
    (show 0 < 2*K*D*mass μ by positivity), eventually_mem_nhdsWithin] with h hu hp
  change 0 < h at hp
  apply controlled_fibers (band_measurable hx.meas) (stripDirections_measurable _ _)
    (by positivity)
  intro p hp'
  have hsub : Prod.mk p ⁻¹' ((band s b h X ×ˢ band s b h X) ∩ stripDirections s (K*h)) ⊆
      band s (intercept s p) ((2*K*D)*h) univ :=
    fun q hq => internal_band hp hk hd hdia hp' hq.1.2 hq.2
  apply (measureReal_mono hsub).trans
  rw [← projected_apply, ← div_le_iff₀ (show 0 < 2*h by positivity)]
  have hu' := (abs_le.mp (hu _ (in_band hp'))).2
  unfold densityWindow at hu'
  linarith only [hu']

end Trace
end Directions
