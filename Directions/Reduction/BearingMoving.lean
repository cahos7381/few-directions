module

public import Directions.Reduction.BearingExternal

/-!
# Both deleted denominators and locally analytic fields in the moving logarithm
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bearing

open scoped Classical Topology Matrix
open Wiring Jet Plex Frost Fekete Filter MeasureTheory
variable {v x y z u d : ℂ} {P A S : Finset ℂ} {l n : ℕ}
open BandGap
variable {μ ν ρ Λ : Measure ℂ} {Q R H S' : ℕ → Finset ℂ} {t : ℕ → ℂ}
  {C α B T R₀ : ℝ} {σ ψ : ℂ → ℂ} {ω : ℕ → ℂ → ℂ}

variable [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

theorem signed_tracks (hD : Cloud atTop Q H ν C α B)
    (hA : Cloud atTop Q R ρ C α B) (hd : ArcLimit Q Λ)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0)
    (hσ : ∀ᶠ i in atTop, ∀ x∈R i, ‖ω i x‖=1)
    {F : ℂ → ℝ} (hf : Continuous F)
    (he : ∀ᶠ i in atTop, ∀ x∈R i, F (project (t i) x) = (ψ (project (t i) x)).re) :
    Tracks atTop R
      (fun i => logWeight (Q i) (signed (Q i) (H i) (R i) (ω i) ψ (t i)))
      (signedField ν ρ Λ F v) := by
  have hy := tracks_constant (factor_limit hd ht hv) R
  have hj := ((jac_tracks hD ht hv).add (jac_tracks hA ht hv)).restrict hA.sub
  have hg := (hy.sub hj).add (projected_tracks hf hA ht)
  obtain ⟨T,-,-,hn,ht'⟩ := local_parameter ht hv
  apply hg.congr
  filter_upwards [ht',hσ,hA.card_pos,he] with i hi hs hp he'
  intro x hx
  rw [log_signed (hn _ hi) (hs x hx) hp,he' x hx]

theorem signed_continuous (hD : Cloud atTop Q H ν C α B)
    (hA : Cloud atTop Q R ρ C α B) (Λ : Measure ℂ) (hv : v.im≠0)
    {F : ℂ → ℝ} (hf : Continuous F) :
    Continuous (signedField ν ρ Λ F v) := by
  refine (continuous_const.sub
    ((hD.continuous_at_view hv).add (hA.continuous_at_view hv))).add ?_
  exact hf.comp (by unfold project;fun_prop : Continuous (project v))

theorem signed_local (hD : Cloud atTop Q H ν C α B)
    (hA : Cloud atTop Q R ρ C α B) (hd : ArcLimit Q Λ)
    (ht : Tendsto t atTop (𝓝 v)) (hv : v.im≠0)
    (hσ : ∀ᶠ i in atTop, ∀ x∈R i, ‖ω i x‖=1)
    (hf : ContinuousOn ψ (Metric.ball 0 R₀)) (hB : 0<B)
    (hs : B*T+B < R₀) (ht' : ‖v‖<T) :
    ∃ F : ℂ → ℝ, Continuous F ∧
      (∀ w : ℂ, ‖w‖≤T → ∀ x : ℂ, ‖x‖≤B → F (project w x)=(ψ (project w x)).re) ∧
      Continuous (signedField ν ρ Λ F v) ∧
      Tracks atTop R
        (fun i => logWeight (Q i) (signed (Q i) (H i) (R i) (ω i) ψ (t i)))
        (signedField ν ρ Λ F v) := by
  obtain ⟨F,hF,hG⟩ := field_extension hf hB ((norm_nonneg _).trans ht'.le) hs
  refine ⟨F,hF,hG,signed_continuous hD hA Λ hv hF,signed_tracks hD hA hd ht hv hσ hF ?_⟩
  filter_upwards [hA.bound,hA.sub,ht.norm.eventually_le_const ht'] with i hb hr hi
  exact fun x hx => hG _ hi _ (hb _ (hr hx))

end Bearing

end Directions
