module

public import Directions.Reduction.CanopyRigidity

/-!
# Cubic envelopes and the exact law at the common center
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Canopy

open Filter MeasureTheory Frost Fekete BandGap
open scoped Classical Topology
variable {Q R S T : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β : ℝ} {φ ψ : ℕ → ℕ} {x v : ℂ} {b : ℕ → ℕ}

variable {u : ℕ → ℂ} {a : ℕ → ℂ → ℂ} {F : ℂ → ℝ}
    {E M ε : ℝ} {r : ℕ → ℕ}
open Bearing
variable [IsProbabilityMeasure μ] {p : ℂ} {t : ℝ}

open HarmonicView Wiring

theorem field_comparison (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hc : Clear μ) :
    ∀ v : ℂ, v.im≠0 → ∀ q∈live μ, ∃ y∈live μ, cubicField μ Λ v q ≤ cubicField μ Λ I y := by
  obtain ⟨p,hp,hm⟩ := (live_disk h).exists_isMinOn (live_nonempty
    (IsProbabilityMeasure.ne_zero μ)) (h.continuous_at_view (v:=I) (by simp)).continuousOn
  intro v hv q hq
  exact ⟨p,hp,cubic_compare h hd hg hc (jamison_projection_minimum h (by simp) hp hm) hv hq⟩

def Central (μ Λ : Measure ℂ) : Prop :=
  Λ.real Set.univ=3/2 ∧ ∃ p∈live μ, Λ = ENNReal.ofReal (3/2) • visible μ p ∧
    (∀ v : ℂ, v.im≠0 → ∀ q : ℂ, U μ v p ≤ U μ v q) ∧ Trace.MatrixMinimum (centered μ p)

theorem central (h : Cloud atTop Q Q μ C α B) (hd : DirectionLaw Q Λ)
    (hg : ∀ᶠ i in atTop, Regular (Q i)) (hc : Clear μ) :
    Central μ Λ := by
  have hm := full_mass h hd hg hc
  exact ⟨hm,jamison_common_center h hd hm (field_comparison h hd hg hc)⟩

omit [IsProbabilityMeasure μ] in
theorem fully_active (hd : AngularControl Q μ Λ) (hc : Central μ Λ) :
    Λ ≪ pairAngles μ ∧ active μ Λ=Λ ∧ NullSingletonClass Λ := by
  obtain ⟨p,hp,he,_⟩ := hc.2
  have hh : Λ ≪ visible μ p := Measure.absolutelyContinuous_of_le_smul he.le
  have ha := (hh.trans (Measure.absolutelyContinuous_of_le (hd.all p hp))).trans hd.ac
  have hl := hd.law.finite
  have := hd.pairProb
  have hg : active μ Λ = Λ := by
    have ht := Measure.rnDeriv_add_singularPart Λ (pairAngles μ)
    rw [(Measure.singularPart_eq_zero ..).mpr ha,add_zero] at ht
    exact ht
  exact ⟨ha,hg,hg ▸ hd.diffuse⟩

end Canopy

end Directions
