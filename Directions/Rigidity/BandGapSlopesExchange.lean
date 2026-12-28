module

public import Directions.Rigidity.BandGapSlopesAtoms

/-!
# Exchange of arbitrary almost-sure observation properties via measurable envelopes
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


theorem slope_exchange [IsFiniteMeasure μ] (h : SlopeLaw μ γ κ)
    {P : ℂ × ℝ → Prop} (hp : ∀ᵐ u ∂μ.prod γ, P u) :
    ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, P (q,u.2) := by
  obtain ⟨S,hS,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ha : ∀ᵐ u ∂μ.prod γ, u ∉ S := by simp only [ae_iff,not_not]; exact hz
  have he := slope_data_transfer h (P:=fun u => u ∉ S) hm.compl ha
  have hu : ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, (q,u.2) ∉ S := by
    apply (slope_transfer_ae h (P:=fun z => (z.2,z.1.2) ∉ S)
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) hm.compl)).mp
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae he] with e he'
    change (e.2,slope e.1 e.2) ∉ S
    rw [slope_symm]
    exact he'
  filter_upwards [hu] with u hq
  filter_upwards [hq] with q hh
  exact by_contra fun hn => hh (hS hn)

theorem slope_ready_target [IsFiniteMeasure μ] [IsFiniteMeasure γ] [NullSingletonClass γ]
    (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, ∀ᵐ q ∂κ u, ObserverReady μ γ κ (q,u.2) :=
  slope_exchange h (slope_observer_ready h)

theorem slope_target_diffuse [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hd : XDiffuse μ) (hn : NoReconstruction μ) (h : SlopeLaw μ γ κ) :
    ∀ᵐ u ∂μ.prod γ, XDiffuse (κ u) := by
  filter_upwards [slope_diffuse hd hn h,slope_on_line hd h] with u hu hv
  exact x_diffuse_of_line hv

end BandGap

end Directions
