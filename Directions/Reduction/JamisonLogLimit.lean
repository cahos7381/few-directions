module

public import Directions.Reduction.FrostSingle
public import Directions.Reduction.JamisonBandGapTangent

/-!
# Uniform logarithmic potentials and energies for all weakly convergent subconfigurations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open MeasureTheory Filter Frost Plex
open scoped Classical Topology
variable {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {C α B r : ℝ} {ι : Type*} {L : Filter ι} [L.NeBot] {P A S : ι → Finset ℂ}
  {T : Set ℂ}

/-- No projection is needed in this sharp truncation bound. -/
theorem jamison_disk_log {Q R : Finset ℂ} {z : ℂ} (hs : DiskCount Q C α)
    (hc : 0<C) (ha : 0<α) (hz : z∈Q) (hr : 0<r) (hu : R⊆Q) :
    (∑ x∈R.erase z, cutoff r ‖x-z‖) ≤ C*Q.card*(r^α/α) := by
  simpa only [Real.one_rpow,mul_one] using
    (finite_log_bound hs hc ha hz hu zero_lt_one (d:=fun x => ‖x-z‖)
      (fun _ => by simp) (by fun_prop) hr).2

theorem jamison_log_jacobian (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, ∀ z∈P i,
      |Real.log ‖jac (A i) v z‖ / ((P i).card:ℝ) - U μ v z| < ε :=
  h.uniform_jac ht hn he

theorem jamison_mutual_log (h : Cloud L P A μ C α B) (g : Cloud L P S ν C α B)
    (ht : IsCompact T) (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, |pairEnergy (P i).card (S i) (A i) v - energy ν μ v| < ε :=
  h.uniform_energy g ht hn he

omit [IsFiniteMeasure μ] [L.NeBot] in
theorem jamison_log_gap (h : Cloud L P A μ C α B) (ht : IsCompact T)
    (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in L, ∀ v∈T, ∀ z∈P i, ∀ x∈P i,
      |Real.log (gap v z x) / ((P i).card:ℝ)| < ε :=
  h.single_gap ht hn he

/-- From finite prediction to uniform convergence of the full logarithmic Jacobian. -/
theorem jamison_prediction_log {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {Q : ℕ → Finset ℂ} (hl : BandGap.EmpiricalLimit Q μ) (hp : ∀ i, (Q i).Nonempty)
    (hi : ∀ i, BandGap.Isotropic (Q i)) (hd : ∀ i, ∀ p∈Q i, ∀ z∈Q i, ‖p-z‖≤B)
    (hg : ∀ i, Wiring.Regular (Q i)) (hs : Tendsto (fun i => (Q i).card) atTop atTop)
    (hc : ∀ i, ¬ Wiring.Sectors.Chief (Q i) 2)
    (hm : ∀ η : ℝ, 0<η → ∀ᶠ i in atTop, ((lines (Q i)).card:ℝ) ≤ (3/2+η)*(Q i).card)
    (ht : IsCompact T) (hn : ∀ v∈T, v.im≠0) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in atTop, ∀ v∈T, ∀ z∈Q i,
      |Real.log ‖jac (Q i) v z‖ / ((Q i).card:ℝ) - U μ v z| < ε := by
  obtain ⟨C,α,hC,hα,hb⟩ := jamison_band_prediction_power hl hp hi hd hg hs hc hm
  have h : Cloud atTop Q Q μ C α B :=
    ⟨hC,hα,hs,.of_forall fun _ => Subset.rfl,Counts.of_disk hC hα hb,
      .of_forall fun i => BandGap.norm_of_diameter (hi i) (hd i),
      (BandGap.live_ae μ).mono (fun _ ha => BandGap.support_diameter hl hi hd ha),
      BandGap.real_empirical_limit hl⟩
  exact h.uniform_jac ht hn he

end Directions
