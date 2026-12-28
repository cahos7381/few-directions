module

public import Directions.Rigidity.BandGapSightSide

/-!
# Horizontal target intervals produce the signed observer witnesses
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {μ ρ σ : Measure ℂ} {p q z : ℂ} {x y l h : ℝ}


abbrev XInterval := ℚ × ℚ

def xInterval (I : XInterval) := Set.Ioo (I.1 : ℝ) (I.2 : ℝ)

def xTube (I : XInterval) : Set ℂ := Complex.re ⁻¹' xInterval I

theorem x_tube_measurable (I : XInterval) : MeasurableSet (xTube I) :=
  measurable_re measurableSet_Ioo

def observerWindow (μ : Measure ℂ) (p : ℂ) (I : XInterval) (v : ℝ)
    (i : Bool) (r : ℝ) := μ.real (xTube I ∩ slope p ⁻¹' halfInterval v i r)

def ObserverNormal (μ : Measure ℂ) (γ : Measure ℝ) (v : ℝ) (p : ℂ)
    (ρ : Measure ℂ) := ∀ I : XInterval,
  SideDensity γ v (observerWindow μ p I v) (ρ.real (xTube I))

def FactorBand (p q : ℂ) (I : XInterval) (l h : ℝ) :=
  ∀ x ∈ xInterval I, l < sightFactor p q x ∧ sightFactor p q x < h

theorem observer_cross (μ : Measure ℂ) [IsFiniteMeasure μ] {I : XInterval}
    (hne : p.re ≠ q.re) (hv : slope p q = v) (hl : 0 < l)
    (hi : FactorBand p q I l h) :
    CrossWindow (observerWindow μ p I v) (observerWindow μ q I v) l h := by
  intro i
  filter_upwards [self_mem_nhdsWithin] with r hr
  constructor <;> refine measureReal_mono ?_ <;> rintro z ⟨hz,hy⟩
  · obtain ⟨h₁,h₂⟩ := hi z.re hz
    exact ⟨hz,(reverse_half hne hv hl h₁ h₂ i hr).1 hy⟩
  obtain ⟨h₁,h₂⟩ := hi z.re hz
  exact ⟨hz,(reverse_half hne hv hl h₁ h₂ i hr).2 hy⟩

theorem witness_of_tube [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {I : XInterval}
    (hne : p.re ≠ q.re) (hv : slope p q = v) (hl : 0 < l)
    (hi : FactorBand p q I l h) (hρ : 0 < ρ (xTube I))
    (hp : ObserverNormal μ γ v p ρ) (hq : ObserverNormal μ γ v q σ) :
    BetweenWitness γ v l h :=
  ⟨_,_,_,_,ENNReal.toReal_pos hρ.ne' (measure_ne_top ρ _),hp I,hq I,observer_cross μ hne hv hl hi⟩

end BandGap

end Directions
