module

public import Addenda.Limits.BandGapUniformSharp

/-!
# Uniform finite anti-concentration at the strict three-halves threshold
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

variable {P S : Finset ℂ} {C α D β δ r : ℝ} {M N : ℕ}

/-- Even slightly above 3/2, a common scale works for every normalized sample
without a chief conic. -/
theorem jamison_band_uniform_nochief :
    ∃ (N : ℕ) (C α δ : ℝ), 1 ≤ C ∧ 0 < α ∧ 0 < δ ∧
      ∀ P : Finset ℂ, General P → Isotropic P → N ≤ P.card → ¬ Chief P 2 →
        ((lines P).card:ℝ) ≤ (3/2 + δ) * P.card → Frost.DiskCount P C α := by
  obtain ⟨M,hM⟩ := BandGap.uniform_nochief
  exact ⟨M+3,(M:ℝ)+1,tolerance M,tolerance M,by simp,tolerance_pos M,tolerance_pos M,hM⟩

/-- A cluster with at least two points on a regular h-gon has cardinality at most
eight times the product of its diameter and the order h. -/
theorem jamison_band_root_cluster {h : ℕ} (hh : 0 < h) (hs : S ⊆ roots h)
    (hn : 1 < S.card) (hd : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ r) :
    (S.card:ℝ) ≤ 8 * h * r :=
  BandGap.group_diameter hh hs hn hd

/-- The regular-polygon branch has a linear disk estimate. -/
theorem jamison_band_fits_disk (hp : 2 < P.card) (hi : Isotropic P) (hf : Jet.fits P)
    (hm : 2*(lines P).card ≤ 3*P.card) : Frost.DiskCount P 24 1 :=
  BandGap.fits_disk_count hp hi hf hm

/-- Uniform estimates apply to every sufficiently large isotropic sample
strictly below the three-halves threshold. -/
theorem jamison_band_uniform_sharp :
    ∃ (N : ℕ) (C α : ℝ), 1 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ P : Finset ℂ, General P → Isotropic P → N ≤ P.card →
        2*(lines P).card + 3 < 3*P.card → Frost.DiskCount P C α :=
  BandGap.uniform_sharp

/-- No normalization is required as input when an affine image is allowed. -/
theorem jamison_band_uniform_affine :
    ∃ (N : ℕ) (C α : ℝ), 1 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ P : Finset ℂ, General P → N ≤ P.card → 2*(lines P).card + 3 < 3*P.card →
        ∃ F : PlaneMap, Regular (P.image F) ∧ Isotropic (P.image F) ∧
          (∀ p ∈ P.image F, ‖p‖ ≤ 512) ∧ Frost.DiskCount (P.image F) C α := by
  obtain ⟨M,C,α,hC,ha,hb,hM⟩ := BandGap.uniform_sharp
  refine ⟨M+3,C,α,hC,ha,hb,?_⟩
  intro P hg hn hm
  have ht := sharp_ratio hm (by norm_num : (0:ℝ) < 1/10)
  obtain ⟨F,hF,hi,hd⟩ := normalized_finite hg (by omega) (by linarith)
  refine ⟨F,hF,hi,hd,hM _ hF.gen hi ?_ ?_⟩
  · rw [card_image_of_injective _ F.injective]
    omega
  rwa [card_image_of_injective _ F.injective, card_lines_affine]

end Directions
