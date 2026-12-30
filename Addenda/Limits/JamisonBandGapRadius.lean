module

public import Directions.Reduction.BandGapRadiusSupport
public import Directions.Reduction.JamisonLogLimit

/-!
# A finite radius estimate and its consequences at the 3/2 endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

/-- An observer beyond radius 512 would force more than 8n/5 directions. -/
theorem jamison_band_radius {W : Finset ℂ} (hg : General W) (hn : Isotropic W)
    (hm : ((lines W).card:ℝ) ≤ 8/5 * W.card) (x : ℂ) (hx : x ∈ W) : ‖x‖ ≤ 512 :=
  BandGap.radius_bound hg hn hm x hx

/-- At the 3/2 threshold, every limiting support lies in one fixed disk. -/
theorem jamison_band_radius_support (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i)) (hg : ∀ i, General (P i))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    live μ ⊆ Metric.closedBall (0 : ℂ) 512 :=
  BandGap.compact_radius hl hp hn hg hm

/-- Atomlessness and two limiting secants require no diameter hypothesis. -/
theorem jamison_band_radius_control (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ (∀ p d, μ (rayLine p d) = 0) ∧
      ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p :=
  BandGap.radius_control hl hp hn hg hsize hc hm

/-- Endpoint power control with only covariance normalization and a weak limit. -/
theorem jamison_band_radius_power (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) :=
  BandGap.radius_power hl hp hn hg hsize hc hm

/-- A fixed radius and projected Jacobian convergence from normalized samples. -/
theorem jamison_radius_cloud (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, Frost.Cloud atTop P P μ C α 512 := by
  obtain ⟨C,α,hC,hα,hb⟩ := jamison_band_radius_power hl hp hn hg hsize hc hm
  have hh := jamison_band_radius_support hl hp hn (fun i => (hg i).gen) hm
  exact ⟨C,α,hC,hα,hsize,.of_forall fun _ => Subset.rfl,Frost.Counts.of_disk hC hα hb,
    BandGap.eventual_radius hn (fun i => (hg i).gen) hm,
    (BandGap.live_ae μ).mono (fun x hx => by simpa using hh hx),
    BandGap.real_empirical_limit hl⟩

theorem jamison_radius_log (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card)
    {T : Set ℂ} (ht : IsCompact T) (ha : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in atTop, ∀ v∈T, ∀ z∈P i,
      |Real.log ‖Plex.jac (P i) v z‖ / ((P i).card:ℝ) - Frost.U μ v z| < ε := by
  obtain ⟨_,_,h⟩ := jamison_radius_cloud hl hp hn hg hsize hc hm
  exact h.uniform_jac ht ha he

end Directions
