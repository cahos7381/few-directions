module

public import Directions.Rigidity.BandGapSightDiffuse

/-!
# An interior support point gives positive conditional mass between observers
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


theorem pick_of_ae {α : Type} [MeasurableSpace α] {ν : Measure α}
    {P : α → Prop} {S : Set α} (hs : 0 < ν S) (hp : ∀ᵐ a ∂ν, P a) :
    ∃ a ∈ S, P a := by
  by_contra! h
  exact hs.ne' (measure_mono_null (fun _ hx => h _ hx) (ae_iff.mp hp))

theorem x_ne_ae (hd : XDiffuse ρ) (x : ℝ) : ∀ᵐ z ∂ρ, z.re ≠ x := by
  rw [ae_iff]
  simpa only [ne_eq,not_not] using hd x

theorem live_nhds {S : Set ℂ} (hz : z ∈ live ρ) (hs : S ∈ 𝓝 z) : 0 < ρ S := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp hs
  exact (hz δ hδ).trans_le (measure_mono he)

theorem intermediate_positive (hz : z ∈ live ρ) (hx : 0 < sightFactor p q z.re) :
    0 < ρ (intermediate p q) :=
  live_nhds hz (((sight_factor_continuous hx).comp (continuous_re.continuousAt (x:=z))).preimage_mem_nhds
    (isOpen_Ioi.mem_nhds (show sightFactor p q z.re ∈ Set.Ioi 0 from hx)))

theorem intermediate_left (hz : z ∈ live ρ) (h₁ : p.re < z.re) (h₂ : z.re < q.re) :
    0 < ρ (intermediate p q) :=
  intermediate_positive hz (div_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))

theorem intermediate_right (hz : z ∈ live ρ) (h₁ : z.re < p.re) (h₂ : q.re < z.re) :
    0 < ρ (intermediate p q) :=
  intermediate_positive hz (div_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂))

end BandGap

end Directions
