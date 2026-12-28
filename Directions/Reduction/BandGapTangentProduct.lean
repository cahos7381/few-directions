module

public import Directions.Reduction.BandGapTangentAverage

/-!
# Weak convergence of the two-point test functions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology

open Wiring Wiring.Sectors

variable {K : Set (ℂ × ℂ)} {e f : ℂ × ℂ} {r δ : ℝ}

variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {P : ℕ → Finset ℂ} {B : ℝ}

theorem row_uniform (hl : EmpiricalLimit P μ) (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (K : Set (ℂ × ℂ)) (hd : 0 < δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ P i,
      |tubeRow (P i) K δ x - tubeIntegral μ K δ x| < ε := by
  by_contra h
  have hbad (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ ∃ x ∈ P i,
      ε ≤ |tubeRow (P i) K δ x - tubeIntegral μ K δ x| := by
    obtain ⟨i,hi,hx⟩ := (frequently_atTop.mp (not_eventually.mp h)) k
    push Not at hx
    exact ⟨i,hi,hx⟩
  choose φ hφ x hx hb using hbad
  have hlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hx' (k : ℕ) : x k ∈ Metric.closedBall (0:ℂ) B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_of_diameter (hn (φ k)) (hdiam (φ k)) _ (hx k)
  obtain ⟨p,_,ψ,hψ,hp⟩ := (isCompact_closedBall (0:ℂ) B).tendsto_subseq hx'
  let j := φ ∘ ψ
  have hj : Tendsto j atTop atTop := hlim.comp hψ.tendsto_atTop
  have hu : Tendsto (fun k => tubeRow (P (j k)) K δ p) atTop (𝓝 (tubeIntegral μ K δ p)) :=
    (row_limit hl K δ p).comp hj
  have hv := ((integral_cont μ K hd).tendsto p).comp hp
  have hw := ((hu.sub hv).abs).add (tendsto_iff_dist_tendsto_zero.mp hp)
  rw [sub_self, abs_zero, add_zero] at hw
  obtain ⟨k,hk⟩ := (hw.eventually_lt_const he).exists
  have hP : (P (j k)).Nonempty := ⟨x (ψ k), hx (ψ k)⟩
  have h₁ := row_diff hP K δ (x (ψ k)) p
  have h₂ := abs_sub_le (tubeRow (P (j k)) K δ (x (ψ k))) (tubeRow (P (j k)) K δ p)
    (tubeIntegral μ K δ (x (ψ k)))
  dsimp only [j, Function.comp_def] at hk h₁ h₂
  linarith [hb (ψ k)]

theorem product_limit (hl : EmpiricalLimit P μ) (hp : ∀ i, (P i).Nonempty)
    (hn : ∀ i, Isotropic (P i))
    (hdiam : ∀ i, ∀ p ∈ P i, ∀ z ∈ P i, ‖p-z‖ ≤ B)
    (K : Set (ℂ × ℂ)) (hd : 0 < δ) :
    Tendsto (fun i => empiricalReal (P i) (tubeRow (P i) K δ)) atTop
      (𝓝 (∫ e, tube K δ e ∂μ.prod μ)) := by
  rw [integral_prod _ (tube_integrable K hd _)]
  have ha : Tendsto (fun i => empiricalReal (P i) (tubeIntegral μ K δ)) atTop
      (𝓝 (∫ x, tubeIntegral μ K δ x ∂μ)) :=
    real_empirical_limit hl _ (integral_cont μ K hd)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hx : 0 < ε/2 := by positivity
  filter_upwards [row_uniform hl hn hdiam K hd hx, Metric.tendsto_nhds.mp ha _ hx] with i hu hv
  have hw := real_diff (hp i) (f := tubeRow (P i) K δ)
    (g := tubeIntegral μ K δ) (fun x hx => (hu x hx).le)
  rw [← Real.dist_eq] at hw
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hw hv).trans_eq (add_halves ε))

end BandGap

end Directions
