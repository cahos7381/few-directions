module

public import Directions.Reduction.BearingChargeLimit

/-!
# The two normalized analytic determinants and their limiting fields
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

open Bearing

theorem jamison_direction_factor (hd : DirectionLaw Q Λ)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => Real.log ‖factor (Q i) (t i)‖ / ((Q i).card:ℝ))
      atTop (𝓝 (Bearing.potential Λ v)) :=
  factor_limit hd.arc ht hv

theorem jamison_cubic_normalized (hp : Regular P) (hn : 0<P.card)
    (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : Polynomial ℂ, G.natDegree ≤ l*(l-1) + l*(2*(lines P).card+3-3*P.card) ∧
      ∀ v : ℂ, v.im ≠ 0 → G.eval v = (hankelOn P v (cubic P v) l + Z).det := by
  obtain ⟨G,hd,he⟩ := jamison_cubic_growth hp hn (fun _ _ => Bearing.constant P ^ 2) Z
  exact ⟨G,hd,fun v hv => by rw [cubic_matrix hp];exact he v hv⟩

theorem jamison_cubic_field [IsFiniteMeasure μ] (h : Cloud atTop Q Q μ C α B)
    (hd : DirectionLaw Q Λ) (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Continuous (cubicField μ Λ v) ∧
      Tracks atTop Q (fun i => logWeight (Q i) (cubic (Q i) (t i))) (cubicField μ Λ v) :=
  ⟨cubic_continuous h _ hv,cubic_tracks h hd ht hv⟩

theorem jamison_signed_normalized {D : Finset ℂ} (hp : Regular P)
    (hd : D ⊆ P) (ha : A ⊆ D) (hf : DifferentiableOn ℂ ψ (Metric.ball 0 R₀))
    (hs : B*T+B < R₀) (hb : ∀ x∈A, ‖x‖≤B) (σ : ℂ → ℂ)
    (Z : Matrix (Fin l) (Fin l) ℂ) :
    ∃ G : ℂ → ℂ, (∀ t : ℂ, ‖t‖ ≤ T → AnalyticAt ℂ G t) ∧ ∀ z : ℂ, z.im ≠ 0 →
      G z = Bearing.charge A σ z * (hankelOn A z (signed P D A σ ψ z) l + Z).det :=
  normalized_transform hp hd ha hf hs hb σ Z

theorem jamison_signed_field [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hD : Cloud atTop Q H ν C α B)
    (hA : Cloud atTop Q R ρ C α B) (hd : DirectionLaw Q Λ)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0)
    (hσ : ∀ᶠ i in atTop, ∀ x∈R i, ‖ω i x‖=1)
    (hf : DifferentiableOn ℂ ψ (Metric.ball 0 R₀)) (hB : 0<B)
    (hs : B*T+B < R₀) (ht' : ‖v‖<T) :
    ∃ F : ℂ → ℝ, Continuous F ∧
      (∀ w : ℂ, ‖w‖≤T → ∀ x : ℂ, ‖x‖≤B → F (project w x)=(ψ (project w x)).re) ∧
      Continuous (signedField ν ρ Λ F v) ∧
      Tracks atTop R
        (fun i => logWeight (Q i) (signed (Q i) (H i) (R i) (ω i) ψ (t i)))
        (signedField ν ρ Λ F v) :=
  signed_local hD hA hd.arc ht hv hσ hf.continuousOn hB hs ht'

theorem jamison_charge_limit [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Cloud atTop Q R μ C α B) (g : Cloud atTop Q H ν C α B)
    (hp : ∀ᶠ i in atTop, Regular (R i ∪ H i))
    (ha : ∀ᶠ i in atTop, Disjoint (R i) (H i))
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0) :
    Tendsto (fun i => Real.log ‖Bearing.charge (R i ∪ H i) (Spire.signs (R i)) (t i)‖ /
      ((Q i).card:ℝ)^2) atTop (𝓝 (compensation μ ν v)) :=
  charge_limit h g hp ha ht hv

end Directions
