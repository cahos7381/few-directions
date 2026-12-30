module

public import Directions.Reduction.BandGapCloudReduction

/-!
# Affine cloud extraction and an equivalent form of sharp rigidity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

open BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- An affine change of coordinates makes the covariance the identity while
keeping real parts distinct. -/
theorem jamison_band_normalize (hg : General S) (hn : 2 < S.card) :
    ∃ F : PlaneMap, Regular (S.image F) ∧ Isotropic (S.image F) :=
  BandGap.plane_normalization hg hn

/-- A bounded family of finite samples has a subsequence converging against
all continuous complex-valued test functions. -/
theorem jamison_band_compact (hp : ∀ i, (P i).Nonempty)
    (hk : IsCompact K) (hs : ∀ i, (↑(P i) : Set ℂ) ⊆ K) :
    ∃ (φ : ℕ → ℕ) (μ : Measure ℂ), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      EmpiricalLimit (P ∘ φ) μ :=
  BandGap.empirical_subsequence hp hk hs

/-- A bounded normalized cloud from arbitrary finite samples in the no-chief regime. -/
theorem jamison_band_affine_cloud (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ᶠ i in atTop, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ : Measure ℂ) (C α : ℝ),
      AffineCloud P φ F μ C α :=
  BandGap.affine_cloud hg hsize hc hm

/-- For the strict inequality one only needs failure of the original conclusion. -/
theorem jamison_band_counter_cloud (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ i, 2 * (lines (P i)).card + 3 < 3 * (P i).card)
    (hc : ∀ i, ¬ Jet.fits (P i)) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ : Measure ℂ) (C α : ℝ),
      AffineCloud P φ F μ C α :=
  BandGap.counter_cloud hg hsize hm hc

/-- If asymptotic rigidity fails, a full normalized cloud of counterexamples exists. -/
theorem jamison_band_sharp_cloud (h : ¬ ∃ N, Jet.rigid_above N) :
    ∃ (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ), SharpCloud Q μ C α :=
  BandGap.sharp_cloud_of_failure h

/-- Exact reduction of the original asymptotic claim to ruling out these clouds. -/
theorem jamison_band_cloud_reduction :
    (∃ N, Jet.rigid_above N) ↔
      ¬ ∃ (Q : ℕ → Finset ℂ) (μ : Measure ℂ) (C α : ℝ), SharpCloud Q μ C α :=
  BandGap.sharp_cloud_reduction

end Directions
