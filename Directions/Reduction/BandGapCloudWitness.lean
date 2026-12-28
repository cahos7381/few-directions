module

public import Directions.Reduction.BandGapCloudNormal
public import Directions.Reduction.FrostCloud

/-!
# Normalized subsequences with a full empirical cloud and geometric information
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

open Wiring Wiring.Sectors

variable {P : ℕ → Finset ℂ} {S : Finset ℂ} {K : Set ℂ} {B : ℝ}

/-- A subsequence, with a separate invertible real affine change of coordinates
for each member. The starting samples need not be bounded or separated in advance. -/
def moved (P : ℕ → Finset ℂ) (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (i : ℕ) :=
  (P (φ i)).image (F i)

theorem moved_card (P : ℕ → Finset ℂ) (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (i : ℕ) :
    (moved P φ F i).card = (P (φ i)).card := card_image_of_injective _ (F i).injective

theorem moved_lines (P : ℕ → Finset ℂ) (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (i : ℕ) :
    (lines (moved P φ F i)).card = (lines (P (φ i))).card :=
  card_lines_affine _ _

/-- A convenient simultaneous output for downstream compactness and potential arguments. -/
structure AffineCloud (P : ℕ → Finset ℂ) (φ : ℕ → ℕ) (F : ℕ → PlaneMap)
    (μ : Measure ℂ) (C α : ℝ) : Prop where
  strict : StrictMono φ
  nonempty : ∀ i, (moved P φ F i).Nonempty
  regular : ∀ i, Regular (moved P φ F i)
  isotropic : ∀ i, Isotropic (moved P φ F i)
  bounded : ∀ i, ∀ p ∈ moved P φ F i, ‖p‖ ≤ 512
  nochief : ∀ i, ¬ Chief (moved P φ F i) 2
  direction : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    ((lines (moved P φ F i)).card : ℝ) ≤ (3/2 + η) * (moved P φ F i).card
  probability : IsProbabilityMeasure μ
  limit : EmpiricalLimit (moved P φ F) μ
  diffuse : NullSingletonClass μ
  graph : NoReconstruction μ
  line : ∀ p d, μ (rayLine p d) = 0
  secants : ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p
  cloud : Frost.Cloud atTop (moved P φ F) (moved P φ F) μ C α 512

theorem normalized_cloud {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, Frost.Cloud atTop P P μ C α 512 := by
  obtain ⟨C,α,hC,hα,hb⟩ := radius_power hl hp hn hg hsize hc hm
  have hgen := fun i => (hg i).gen
  refine ⟨C,α,hC,hα,hsize,Eventually.of_forall fun _ => Subset.rfl,
    Frost.Counts.of_disk hC hα hb, eventual_radius hn hgen hm, ?_, real_empirical_limit hl⟩
  refine (live_ae μ).mono fun z hz => ?_
  have h := Metric.mem_closedBall.mp (compact_radius hl hp hn hgen hm hz)
  rwa [dist_zero_right] at h

end BandGap

end Directions
