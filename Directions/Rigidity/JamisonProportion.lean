module

public import Directions.Rigidity.Mantle27Proportion

/-!
# Ordinary cuts of exact prescribed proportions from a countable set of masks
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle
open scoped Classical Topology

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L B H K ε r : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
variable {P : (ℂ → ℝ) → (ℂ → ℝ) → ℝ}
variable {σ : Measure ℝ} [IsFiniteMeasure σ] {M a : ℝ} {U V : Set ℝ}

theorem jamison_retained_cut (hh : MaskPencil μ σ S T D r H R U a)
    (hp : PointLaw μ B) (hm : PlaneLogBound μ M) (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hD : MeasurableSet D)
    (ha : S ∪ T ⊆ D) (hr : r ∈ Icc (0:ℝ) 1) (hc : ChartDomain B K H R a U V) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 W, AngularData μ s C 𝒜 W →
      RetainedCut μ s (rowPair μ C W) (σ.rnDeriv volume s).toReal r S T D :=
  hh.retained hp hm hv hS hT hD ha hr hc

theorem jamison_ordinary_cuts (hp : PointLaw μ B) (hm : PlaneLogBound μ M)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hc : ChartDomain B K H R a U V)
    (ht : DensePencils μ σ H R U a) : OrdinaryCuts μ σ U :=
  ordinary_cuts hp hm hv hc ht

end Directions
