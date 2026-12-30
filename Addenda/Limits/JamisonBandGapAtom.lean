module

public import Directions.Reduction.BandGapAtomPower
public import Directions.Reduction.JamisonLogLimit

/-!
# Non-atomicity and uniform power-law control at the 3/2 endpoint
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

/-- Geometric cost of populating disjoint small clusters at fixed noncollinear sites. -/
theorem jamison_band_weight_sites {W V : Finset ℂ} {r δ : ℝ}
    (hg : General W) (hn : ¬ Collinear ℝ (↑V : Set ℂ))
    (hr : 0 < r) (hd : 0 < δ) (hs : Spaced V r) (hs' : Spaced (codes V) δ)
    (hf : Faithful V r δ) (hm : ∀ z ∈ V, (parcel W r z).Nonempty) :
    2 * (∑ x ∈ V, (parcel W r x).card) ≤ (lines W).card + (lines V).card :=
  BandGap.parcel_weighted hg hn hr hd hs hs' hf hm

/-- Reconstruction is already forbidden when only the targets are diffuse. -/
theorem jamison_band_local_graph (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card) (hc : ∀ i, ¬ Chief (P i) 2) :
    LocalGraph μ :=
  BandGap.localized hl hp hn hdiam hg hsize hm hc

/-- One atom can see only finitely many directions to the limiting support. -/
theorem jamison_band_fan {x : ℂ}
    (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hg : ∀ i, General (P i))
    (hm : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card)
    (hx : x ∈ atoms μ) : (rays (live μ) x).Finite :=
  BandGap.finite_rays hl hp hg hm hx

/-- In a normalized sequence, non-atomicity is a consequence. -/
theorem jamison_band_no_atoms (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) : NullSingletonClass μ :=
  BandGap.limit_no_atoms hl hp hn hdiam hg hsize hc hm

/-- All point and line masses vanish, and almost every support point has
at least two distinct limiting secant directions. -/
theorem jamison_band_atom_control (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    NullSingletonClass μ ∧ NoReconstruction μ ∧ (∀ p d, μ (rayLine p d) = 0) ∧
      ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p :=
  BandGap.atom_control hl hp hn hdiam hg hsize hc hm

/-- The endpoint power law uses only the bounded normalized sequence,
finite geometric hypotheses, and existence of the empirical limit. -/
theorem jamison_band_power_normalized (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) :=
  BandGap.atom_power hl hp hn hdiam hg hsize hc hm

/-- All normalized samples meet the hypotheses of uniform logarithmic convergence. -/
theorem jamison_band_cloud (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, Frost.Cloud atTop P P μ C α B := by
  obtain ⟨C,α,hC,hα,hb⟩ := jamison_band_power_normalized hl hp hn hdiam hg hsize hc hm
  exact ⟨C,α,hC,hα,hsize,.of_forall fun _ => Subset.rfl,Frost.Counts.of_disk hC hα hb,
    .of_forall fun i => BandGap.norm_of_diameter (hn i) (hdiam i),
    (BandGap.live_ae μ).mono (fun _ ha => BandGap.support_diameter hl hn hdiam ha),
    BandGap.real_empirical_limit hl⟩

theorem jamison_band_log (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card)
    {T : Set ℂ} (ht : IsCompact T) (ha : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in atTop, ∀ v∈T, ∀ z∈P i,
      |Real.log ‖Plex.jac (P i) v z‖ / ((P i).card:ℝ) - Frost.U μ v z| < ε := by
  obtain ⟨_,_,h⟩ := jamison_band_cloud hl hp hn hdiam hg hsize hc hm
  exact h.uniform_jac ht ha he

end Directions
