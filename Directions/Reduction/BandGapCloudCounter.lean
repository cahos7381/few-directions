module

public import Directions.Reduction.BandGapCloudExtract
public import Directions.Conic.JamisonCompletion

/-!
# The original strict threshold supplies the no-chief-curve hypothesis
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

theorem chief_fits_large (hg : General S) (hn : 1152000000 ≤ S.card)
    (hm : 2 * (lines S).card + 3 < 3 * S.card) (hc : Chief S 2) : Jet.fits S := by
  obtain ⟨X,hX,hq,hc',_⟩ := hc
  exact (Jet.two_thirds_iff hg hn hm).mpr ⟨X,hX,hq,by omega⟩

theorem sharp_ratio (hm : 2 * (lines S).card + 3 < 3 * S.card)
    {η : ℝ} (he : 0 < η) : ((lines S).card:ℝ) ≤ (3/2 + η) * S.card := by
  have hh : 2 * ((lines S).card:ℝ) + 3 < 3 * S.card := by exact_mod_cast hm
  linarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) S.card)]

theorem counter_cloud (hg : ∀ i, General (P i))
    (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hm : ∀ i, 2 * (lines (P i)).card + 3 < 3 * (P i).card)
    (hc : ∀ i, ¬ Jet.fits (P i)) :
    ∃ (φ : ℕ → ℕ) (F : ℕ → PlaneMap) (μ : Measure ℂ) (C α : ℝ),
      AffineCloud P φ F μ C α := by
  have hh : ∀ᶠ i in atTop, ¬ Chief (P i) 2 := by
    filter_upwards [hsize.eventually (eventually_ge_atTop 1152000000)] with i hi
    exact fun h => hc i (chief_fits_large (hg i) hi (hm i) h)
  exact affine_cloud hg hsize hh
    (fun _ he => Eventually.of_forall fun i => sharp_ratio (hm i) he)

theorem affine_fits (F : PlaneMap) (h : Jet.fits (S.image F)) : Jet.fits S := by
  obtain ⟨L,hL⟩ := h
  rw [image_image, card_lines_affine] at hL
  exact ⟨F.trans L,hL⟩

end BandGap

end Directions
