module

public import Directions.Reduction.Trace27Averages

/-!
# Uniformly translated short windows at a differentiability point
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {η : Measure ℝ} {b M K ε : ℝ}

/-- The exact primitive derivative for a finite line law. -/
abbrev DensityAt (η : Measure ℝ) (b M : ℝ) :=
  HasDerivAt (lineCDF η) M b

def densityWindow (η : Measure ℝ) (u K h : ℝ) :=
  η.real (Ioc (u - K*h) (u + K*h)) / (2*h)

theorem density_error (hd : DensityAt η b M) (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : ℝ, |u-b| ≤ K*h →
      |lineCDF η u - lineCDF η b - (u-b)*M| ≤ ε*h := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp
    (hd.isLittleO.def (div_pos he hk))
  filter_upwards [(eventually_lt_nhds (div_pos hδ hk)).filter_mono nhdsWithin_le_nhds]
    with h ht
  intro u hu
  have hu' : dist u b < δ := by
    rw [Real.dist_eq]
    exact hu.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp ht)
  have he' := hh hu'
  simp only [Real.norm_eq_abs, smul_eq_mul] at he'
  apply le_trans he'
  apply le_trans (mul_le_mul_of_nonneg_left hu (div_pos he hk).le)
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']

theorem density_uniform [IsFiniteMeasure η] (hd : DensityAt η b M)
    (hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ u : ℝ, |u-b| ≤ h →
      |densityWindow η u K h - K*M| ≤ ε := by
  filter_upwards [density_error hd (show 0 < K + 1 by linarith) he,
    eventually_mem_nhdsWithin] with h hh hpos
  change 0 < h at hpos
  intro u hu
  have hl : |u - K*h - b| ≤ (K+1)*h := by
    rw [abs_le] at hu ⊢
    constructor <;> linarith only [hu.1, hu.2, mul_pos hk hpos]
  have hr : |u + K*h - b| ≤ (K+1)*h := by
    rw [abs_le] at hu ⊢
    constructor <;> linarith only [hu.1, hu.2, mul_pos hk hpos]
  have h₁ := abs_le.mp (hh _ hl)
  have h₂ := abs_le.mp (hh _ hr)
  have hb : u - K*h ≤ u + K*h := by linarith only [mul_pos hk hpos]
  have hh' : 0 < 2*h := by positivity
  rw [densityWindow, lineCDF_Ioc hb, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hh']
    linarith only [h₁.1, h₂.2]
  · rw [sub_le_comm, le_div_iff₀ hh']
    linarith only [h₁.2, h₂.1]

theorem density_center [IsFiniteMeasure η] (hd : DensityAt η b M) (hk : 0 < K) :
    Tendsto (densityWindow η b K) (𝓝[>] 0) (𝓝 (K*M)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [density_uniform hd hk (half_pos he), eventually_mem_nhdsWithin]
    with h hh hpos
  rw [Real.dist_eq]
  exact (hh b (by rw [sub_self, abs_zero]; exact le_of_lt hpos)).trans_lt (half_lt_self he)

end Trace
end Directions
