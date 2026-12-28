module

public import Directions.Reduction.Trace27Observation

/-!
# Uniform local bounds using an observer in an occupied strip
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
variable {s b h D K l m : ℝ} {X Y : Set ℝ}

theorem pos_magnify (hk : 0 < K) :
    Tendsto (fun x : ℝ => K*x) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa only [mul_zero] using
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul K)
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact mul_pos hk hx

theorem bandMass_observer [IsFiniteMeasure ρ] (ho : ObservationBound ρ Λ) (hh : 0 < h) (hk : 0 < K)
    (hg : gapAcross (2/K) X Y) (hn : 0 < bandMass ρ s b Y h) :
    ρ.real (band s b h X) ≤ Λ.real (Ioc (s-2*(K*h)) (s+2*(K*h))) := by
  have hn' : 0 < ρ.real (band s b h Y) := by
    rw [bandMass, lt_div_iff₀ (by positivity), zero_mul] at hn
    exact hn
  obtain ⟨r,hr,hc⟩ := ho.exists_in hn'
  apply le_trans _ (hc _ measurableSet_Ioc)
  refine measureReal_mono ?_
  intro p hp
  obtain ⟨h₁,h₂⟩ := observer_band hh hk hg hp hr
  have ht : 0 < K*h := by positivity
  exact ⟨h₁, by linarith only [(abs_le.mp h₂).1,ht], by linarith only [(abs_le.mp h₂).2,ht]⟩

def farBound (K l : ℝ) := 2*K*|l|+1

theorem farBound_pos (hk : 0 < K) (l : ℝ) : 0 < farBound K l := by
  unfold farBound
  positivity

theorem far_mass [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (ho : ObservationBound ρ Λ)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hg : gapAcross (2/K) X Y)
    (hn : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < bandMass ρ s b Y h) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, bandMass ρ s b X h ≤ farBound K l := by
  have ht : 2*K*l < farBound K l := by
    unfold farBound
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self l)
      (show 0 ≤ 2*K by positivity)]
  filter_upwards [hn, (density_center hl (show 0 < 2*K by positivity)).eventually
    (eventually_le_nhds ht), eventually_mem_nhdsWithin] with h hy hv hp
  change 0 < h at hp
  have hu := bandMass_observer ho hp hk hg hy
  rw [← mul_assoc 2 K h] at hu
  exact (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ 2*h)).trans hv

def innerBound (K l : ℝ) := 2*K^2*(|l|+1)

theorem innerBound_pos (hk : 0 < K) (l : ℝ) : 0 < innerBound K l := by
  unfold innerBound
  positivity

theorem far_internal [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] (ho : ObservationBound ρ Λ)
    (hl : DensityAt Λ s l) (hk : 0 < K) (hd : 0 < D) (hx : Horizon X)
    (hg : gapAcross (2/K) X Y) (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D)
    (hn : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < bandMass ρ s b Y h) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (ρ.prod ρ).real ((band s b h X ×ˢ band s b h X) ∩ stripDirections s (K*h)) ≤
        ρ.real (band s b h X) * ((innerBound K l * D)*(2*h)) := by
  have hpos : 0 < 2*K*D := by positivity
  filter_upwards [hn, (pos_magnify hk).eventually (density_uniform hl hpos hpos),
    eventually_mem_nhdsWithin] with h hy hv hh
  change 0 < h at hh
  rw [bandMass, lt_div_iff₀ (by positivity), zero_mul] at hy
  obtain ⟨r,hr,hc⟩ := ho.exists_in hy
  have hb := innerBound_pos hk l
  apply controlled_fibers (band_measurable hx.meas) (stripDirections_measurable _ _)
    (by positivity)
  intro p hp
  have hu := (abs_le.mp (hv _ (observer_band hh hk hg hp hr).2)).2
  unfold densityWindow at hu
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)] at hu
  let W := Ioc (slopeOf r p - 2*K^2*D*h) (slopeOf r p + 2*K^2*D*h)
  have hsub : Prod.mk p ⁻¹' ((band s b h X ×ˢ band s b h X) ∩ stripDirections s (K*h)) ⊆
      observed r W := fun q hq => observer_variation hh hk hd hg hdia hp hr hq.1.2 hq.2
  apply (measureReal_mono hsub).trans ((hc _ measurableSet_Ioc).trans _)
  have he : 2*K^2*D*h = 2*K*D*(K*h) := by ring
  unfold innerBound
  rw [he]
  apply hu.trans
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self l) hpos.le)
    (show 0 ≤ 2*(K*h) by positivity)
  linarith only [ht]

end Trace
end Directions
