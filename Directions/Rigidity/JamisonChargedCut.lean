module

public import Directions.Rigidity.Mantle27HankelCharge
public import Directions.Rigidity.Mantle27AngleLimit
public import Directions.Rigidity.Mantle27Best

/-!
# From a holomorphic pencil to the two-sided angular inequality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Filter MeasureTheory Set Mantle
open scoped Classical Topology

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B b : ℝ} {D : ℂ → ℝ} {F : ℂ → ℂ} {U V : Set ℝ} {T : ℝ}
  {S T' : Set ℂ}

theorem jamison_angular_forms (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) :
    ∀ᵐ s : ℝ, ∃ C 𝒜 R, AngularData μ s C 𝒜 R :=
  ae_angularData hv

theorem jamison_charged_cut (hp : PointLaw μ B)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ)
    (hS : MeasurableSet S) (hT : MeasurableSet T') (hd : Fraction μ D)
    (hb : ∃ f, Capped μ (mark (S ∪ T')) b f)
    (hf : Continuous F) (hq : Quiet F B V)
    (hu : IsOpen U) (hc : IsCompact V) (ht : 0 < T)
    (hmarg : ∀ x ∈ U, Metric.closedBall x T ⊆ V)
    (hh : ∀ x ∈ U, ∀ t ∈ Ioo (0:ℝ) T,
      Pencil (chargedValue μ (mark (S ∪ T')) D b F (pencilCharge μ σ b S T')) x t) :
    ∀ᵐ s : ℝ, s ∈ U → ∀ C 𝒜 R, AngularData μ s C 𝒜 R →
      RealCut μ (mark (S ∪ T')) D b F s (rowPair μ C R)
        (b*(σ.rnDeriv volume s).toReal +
          (1/2)*(rowPair μ C R (mark S) (mark S)+rowPair μ C R (mark T') (mark T'))) :=
  pencil_charged_cut hp hv hS hT hd hb hf hq hu hc ht hmarg hh

end Directions
