module

public import Directions.Rigidity.BandGapCompareLower

/-!
# Signed differentiation and reversed window inclusions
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

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


def SideDensity (γ : Measure ℝ) (v : ℝ) (A : Bool → ℝ → ℝ) (a : ℝ) :=
  ∀ i, Tendsto (fun r => (A i r - a * side γ v i r) / window γ v r)
      (𝓝[>] 0) (𝓝 0)

def CrossWindow (A B : Bool → ℝ → ℝ) (l h : ℝ) :=
  ∀ i, ∀ᶠ r in 𝓝[>] (0:ℝ), B (!i) (l*r) ≤ A i r ∧ A i r ≤ B (!i) (h*r)

def BetweenWitness (γ : Measure ℝ) (v l h : ℝ) :=
  ∃ A B a b, 0 < a ∧ SideDensity γ v A a ∧ SideDensity γ v B b ∧ CrossWindow A B l h

def BetweenScales (γ : Measure ℝ) (v : ℝ) : Set ℝ :=
  {s | 0 < s ∧ ∀ l h : ℝ, 0 < l → l < s → s < h → BetweenWitness γ v l h}

def totalWindow (A : Bool → ℝ → ℝ) (r : ℝ) := A true r + A false r

def TotalDensity (m : ℝ → ℝ) (A : Bool → ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun r => totalWindow A r / m r) (𝓝[>] 0) (𝓝 a)

theorem total_density [IsFiniteMeasure γ] [NullSingletonClass γ]
    (hp : WindowPositive γ v) (ha : SideDensity γ v A a) :
    TotalDensity (window γ v) A a := by
  have hs := ((ha true).add (ha false)).add_const a
  rw [add_zero,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [hp] with r hr
  rw [totalWindow,← add_div, div_add' _ _ _ hr.ne']
  congr 1
  rw [window_split γ v r]
  ring

theorem total_cross (hc : CrossWindow A B l h) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      totalWindow B (l*r) ≤ totalWindow A r ∧ totalWindow A r ≤ totalWindow B (h*r) := by
  filter_upwards [hc true,hc false] with r hr hr'
  rw [totalWindow,totalWindow,totalWindow,add_comm (A true _)]
  exact ⟨add_le_add hr'.1 hr.1,add_le_add hr'.2 hr.2⟩

end BandGap

end Directions
