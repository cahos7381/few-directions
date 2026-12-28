module

public import Directions.Reduction.Trace27Column

/-!
# Singular projected incidences are inactive across a positive horizontal gap
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ} {X Y : Set ℝ} {s b l R : ℝ}

theorem InfiniteRate.empty_band [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hu : InfiniteRate (projected ρ s X) b)
    (ho : ObservationBound ρ Λ) (hl : DensityAt Λ s l) (hg : Apart X Y) :
    ∃ h : ℝ, 0 < h ∧ ρ (band s b h Y) = 0 := by
  obtain ⟨d,hd,hg⟩ := hg
  let K := 2/d
  have hk : 0 < K := by unfold K; positivity
  have ha : gapAcross (2/K) X Y := by
    rw [show 2/K = d by unfold K; field_simp]
    exact hg
  by_contra! hn
  have ht : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < bandMass ρ s b Y h := by
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    change 0 < h at hh
    unfold bandMass Measure.real
    exact div_pos (ENNReal.toReal_pos (hn h hh) (measure_lt_top _ _).ne) (by positivity)
  obtain ⟨h,h₁,h₂⟩ := ((hu _ (farBound_pos hk l)).and (far_mass ho hl hk ha ht)).exists
  rw [densityWindow,one_mul,projected_apply] at h₁
  exact h₁.not_ge h₂

theorem InfiniteRate.empty_cone [IsFiniteMeasure ρ] [IsFiniteMeasure Λ]
    (hu : InfiniteRate (projected ρ s X) b)
    (ho : ObservationBound ρ Λ) (hl : DensityAt Λ s l) (hg : Apart X Y)
    (hp : HorizontalBound ρ R) (hr : 0 ≤ R) (hy : MeasurableSet Y) (a : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, coneMass (column ρ Y) s b a h = 0 := by
  obtain ⟨d,hd,hz⟩ := hu.empty_band ho hl hg
  let T := R+|a|+1
  have ht : 0 < T := by unfold T; positivity
  filter_upwards [(eventually_lt_nhds (div_pos hd ht)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with h hh h₀
  change 0 < h at h₀
  have he : column ρ Y (coneAt s b a h) = 0 := by
    rw [column,Measure.restrict_apply' (measurable_fst hy)]
    apply nonpos_iff_eq_zero.mp
    apply le_trans _ hz.le
    apply measure_mono_ae
    filter_upwards [hp] with p h₁
    rintro ⟨h₂,h₃⟩
    have hx : |p.1-a| ≤ T := (abs_sub _ _).trans (by unfold T; linarith only [h₁])
    have ht' : |intercept s p-b| < d :=
      lt_of_lt_of_le h₂ ((mul_le_mul_of_nonneg_left hx h₀.le).trans ((lt_div_iff₀ ht).mp hh).le)
    exact ⟨h₃,by linarith only [(abs_lt.mp ht').1],by linarith only [(abs_lt.mp ht').2]⟩
  rw [coneMass,Measure.real,he,ENNReal.toReal_zero]

end CutKernel

end Trace
end Directions
