module

public import Directions.Reduction.HarmonicViewAxes

/-!
# The central observer of a cubic envelope
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter HarmonicView BandGap Frost Bearing
open scoped Classical Topology

variable {Q : ℕ → Finset ℂ} {μ Λ ν : Measure ℂ} {C α B : ℝ}

theorem jamison_direction_identify [IsFiniteMeasure Λ] [IsFiniteMeasure ν]
    (h : OnRing Λ) (k : OnRing ν) (hm : Λ.real Set.univ=ν.real Set.univ)
    (hl : ∀ v : ℂ, v.im≠0 → Bearing.potential ν v ≤ Bearing.potential Λ v) :
    Λ=ν :=
  potential_identify h k hm hl

theorem jamison_projection_minimum [IsFiniteMeasure μ] {A : ℕ → Finset ℂ}
    (h : Cloud atTop Q A μ C α B) {v p : ℂ} (hv : v.im≠0) (hp : p ∈ live μ)
    (hm : IsMinOn (U μ v) (live μ) p) (q : ℂ) : U μ v p ≤ U μ v q :=
  plane_min h hv hp hm q

theorem jamison_common_center [IsProbabilityMeasure μ]
    (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hm : Λ.real Set.univ=3/2)
    (hc : ∀ v : ℂ, v.im≠0 → ∀ q ∈ live μ,
      ∃ y ∈ live μ, cubicField μ Λ v q ≤ cubicField μ Λ I y) :
    ∃ p ∈ live μ, Λ = ENNReal.ofReal (3/2) • visible μ p ∧
      (∀ v : ℂ, v.im≠0 → ∀ q : ℂ, U μ v p ≤ U μ v q) ∧
      Trace.MatrixMinimum (centered μ p) := by
  have := hd.finite
  obtain ⟨p,hp,hcp⟩ := pick_observer h hd.unit hc
  have hall : ∀ v : ℂ, v.im≠0 → ∀ q : ℂ, U μ v p ≤ U μ v q :=
    fun _ hv => plane_min h hv hp (observer_min h hd.unit hm hp hcp hv)
  exact ⟨p,hp,observer h hd.unit hm hp hcp,hall,axes_minimum h hall⟩

end Directions
