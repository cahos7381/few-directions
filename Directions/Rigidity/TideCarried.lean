module

public import Directions.Rigidity.TideVanishing
public import Directions.Rigidity.JamisonWolff

/-!
# A finite-length carrier at equilibrium, with no external harmonic measure theorem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff

open Filter MeasureTheory Set Metric BandGap
open scoped Classical Topology ENNReal
variable {μ ν : Measure ℂ} {K E S : Set ℂ} {n k : ℕ} {c e r R M A : ℝ} {p z : ℂ}


theorem thin_null [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ᵐ p ∂μ, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) : μ (thin μ) = 0 := by
  by_contra h
  obtain ⟨S,hs,hp,hl⟩ := select_uniform (pos_iff_ne_zero.mpr h)
  obtain ⟨E,he,hc,hn,ht⟩ := trimmed hs hp hm
  have hu : uniformLight μ E := by
    intro A hA
    obtain ⟨r,hr,hq⟩ := hl A hA
    exact ⟨r,hr,fun p hh => hq p (he hh)⟩
  exact hn.ne' (compact_minima hk hμ hc hu hz ht)

theorem carried_minima [IsFiniteMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    (hz : ∀ z : ℂ, LogRegular μ z)
    (hm : ∀ᵐ p ∂μ, ∀ z : ℂ, planeLog μ p ≤ planeLog μ z) : LengthCarried μ := by
  apply carried_of_positive_density
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (thin_null hk hμ hz hm)] with z hw
  exact fun h => hw (mem_thin h)

theorem equilibrium_length [IsProbabilityMeasure ν] (hk : IsCompact K)
    (h : Mantle.Disc.Equilibrium K ν e) : LengthCarried ν := by
  apply carried_minima hk h.carried (fun z => Oasis.slope_regular (h.regular z))
  filter_upwards [h.flat] with p hp
  exact fun z => hp.trans_le (h.floor z)

theorem length_principle : DeltaLength.Wolff := by
  intro K ν _ e ho h
  exact equilibrium_length ho.compact h

end Wolff

end Directions
