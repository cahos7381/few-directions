module

public import Addenda.Limits.BandGapMinimaCover

/-!
# Real minima, lower levels and genuine infimum sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {μ ν : Measure ℂ} {p z w : ℂ} {r R A c e : ℝ} {K E S : Set ℂ}


theorem minimum_iff_extended_inf :
    globalMinimum μ p ↔ extendedPlaneLog μ p = ⨅ z, extendedPlaneLog μ z := by
  exact ⟨fun h => le_antisymm (le_ciInf h) (ciInf_le' _ p),
    fun h z => h.trans_le (ciInf_le' _ z)⟩

theorem minimum_iff_isMinOn (hz : ∀ z, LogRegular μ z) :
    globalMinimum μ p ↔ IsMinOn (planeLog μ) Set.univ p := by
  rw [isMinOn_univ_iff,minimum_iff_plane hz]

theorem minimum_iff_real_inf (hz : ∀ z, LogRegular μ z)
    (hb : BddBelow (Set.range (planeLog μ))) :
    globalMinimum μ p ↔ planeLog μ p = ⨅ z, planeLog μ z := by
  rw [minimum_iff_plane hz]
  exact ⟨fun h => le_antisymm (le_ciInf h) (ciInf_le hb p),
    fun h z => h.trans_le (ciInf_le hb z)⟩

theorem minimum_set_eq_level (hz : ∀ z, LogRegular μ z)
    (hf : ∀ z, e ≤ planeLog μ z) (ha : ∃ z, planeLog μ z = e) :
    {p | globalMinimum μ p} = {p | planeLog μ p = e} := by
  exact Set.ext fun _ => minimum_iff_level hz hf ha

theorem global_level_density [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hz : ∀ z, LogRegular μ z)
    (hf : ∀ z, e ≤ planeLog μ z) :
    ∀ᵐ p ∂μ, planeLog μ p = e → 0 < upperLinearDensity μ p := by
  filter_upwards [global_minima_upper hk hμ] with p hp he
  exact hp ((minimum_iff_level hz hf ⟨p,he⟩).mpr he)

theorem global_level_carried [IsFiniteMeasure μ] (hk : IsCompact K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hz : ∀ z, LogRegular μ z)
    (hf : ∀ z, e ≤ planeLog μ z) :
    LengthCarried (μ.restrict {p : ℂ | planeLog μ p = e}) := by
  by_cases ha : ∃ z, planeLog μ z = e
  · rw [← minimum_set_eq_level hz hf ha]
    exact global_minima_carried hk hμ
  push Not at ha
  exact ⟨upperDensityBorel μ,upper_borel_finite μ,by simp [ha]⟩

end BandGap

end Directions
