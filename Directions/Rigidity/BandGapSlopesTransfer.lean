module

public import Directions.Rigidity.BandGapSlopesTarget

/-!
# Transferring normality to the second observer by exchange of the original pair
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

variable {ν : Measure ℝ} {k : ℝ → ENNReal} {f : ℝ → ℝ} {I : XInterval}

variable {κ : ℂ × ℝ → Measure ℂ}

variable {F M : ℝ → ℝ}

variable {S T : Set ℝ} {U : Set ℂ}

variable {B : Set ℂ}


theorem slope_transfer_ae (h : SlopeLaw μ γ κ) {P : ((ℂ × ℝ) × ℂ) → Prop}
    (hm : MeasurableSet {z | P z}) :
    (∀ᵐ e ∂μ.prod μ, P (slopeObservation e)) ↔
      ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, P (u,q) := by
  let E := {z | P z}ᶜ
  have he : MeasurableSet E := hm.compl
  rw [ae_iff]
  change μ.prod μ (slopeObservation ⁻¹' E) = 0 ↔ _
  rw [h.disintegrate E he,lintegral_eq_zero_iff (h.sections E he)]
  exact eventually_congr (Eventually.of_forall fun u => (ae_iff (μ:=κ u)
    (p:=fun q => P (u,q))).symm)

theorem slope_data_transfer (h : SlopeLaw μ γ κ) {P : ℂ × ℝ → Prop}
    (hm : MeasurableSet {u | P u}) (hp : ∀ᵐ u ∂μ.prod γ, P u) :
    ∀ᵐ e ∂μ.prod μ, P (slopeData e) := by
  apply (slope_transfer_ae h (P:=fun z => P z.1) (measurable_fst hm)).mpr
  filter_upwards [hp] with u hu
  exact Eventually.of_forall fun _ => hu

end BandGap

end Directions
