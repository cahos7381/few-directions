module

public import Directions.Reduction.BandGapTangentNonline

/-!
# Power-law anti-concentration from the no-chief-curve prediction bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

variable [NullSingletonClass μ]

theorem two_limits_ae (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (ho : NoReconstruction μ) : ∀ᵐ p ∂μ, p ∈ live μ ∧ TwoLimits (live μ) p := by
  have hsec := secants_ae (live_compact hl hn hdiam) ho
  have hb : ∀ᵐ z ∂μ, ‖z‖ ≤ B := (live_ae μ).mono fun z hz => support_diameter hl hn hdiam hz
  obtain ⟨hz,hi⟩ := isotropic_limit hl hn
  filter_upwards [live_ae μ,hsec] with p hp hs
  refine ⟨hp, ?_⟩
  obtain ⟨q,hq⟩ := hs.exists
  by_contra h
  refine no_single_view hb hz hi p (code (q-p)) ?_
  filter_upwards [hs] with z hsec'
  by_contra he
  exact h ⟨_,_,he,hsec',hq⟩

theorem prediction_power (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (hg : ∀ i, Regular (P i)) (hsize : Tendsto (fun i => (P i).card) atTop atTop)
    (hc : ∀ i, ¬ Chief (P i) 2)
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ((lines (P i)).card : ℝ) ≤ (3/2 + η) * (P i).card) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ᶠ i in atTop, ∀ z : ℂ, ∀ r : ℝ, 0 ≤ r →
      (((P i).filter (fun p => ‖p-z‖ ≤ r)).card:ℝ) ≤
        max 1 (C * (P i).card * r^α) := by
  have hm' : ∀ᶠ i in atTop, (lines (P i)).card ≤ 2*(P i).card := by
    filter_upwards [hm (1/2) (by norm_num)] with i hi
    norm_num at hi
    exact_mod_cast hi
  have ho := no_reconstruction hl hp hn hdiam hg hsize hm' hc
  exact endpoint_power (fun i => (hg i).gen) hl hp hn hdiam (fun p h => h)
    (two_limits_ae hl hn hdiam ho) hm

end BandGap

end Directions
