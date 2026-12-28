module

public import Directions.Reduction.BandGapAngularCluster
public import Directions.Reduction.FrostUniform

/-!
# Uniform tests on bounded empirical samples without small-ball assumptions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace BandGap.Tint

open MeasureTheory Filter Frost
open scoped Classical Topology ENNReal
variable {μ : Measure ℂ} [IsProbabilityMeasure μ] {B : ℝ}
variable {Q : ℕ → Finset ℂ}

theorem bounded (hp : ∀ i, (Q i).Nonempty) (hb : ∀ i, ∀ z ∈ Q i, ‖z‖ ≤ B)
    (hl : EmpiricalLimit Q μ) : ∀ᵐ z ∂μ, ‖z‖ ≤ B := by
  filter_upwards [live_ae μ] with x hx
  by_contra! he
  obtain ⟨i,p,hp',hd⟩ := (live_accumulates hp hl hx _ (sub_pos.mpr he)).exists
  have hn := abs_norm_sub_norm_le p x
  rw [dist_eq_norm] at hd
  linarith [hb i p hp',neg_le_abs (‖p‖-‖x‖)]

theorem test_error (h : ∀ᵐ p ∂μ, ‖p‖ ≤ B) {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (_he : 0≤ε)
    (hfg : ∀ x : ℂ, ‖x‖≤B → |f x-g x|≤ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ|≤ε := by
  rw [←integral_sub (continuous_integrable h hf) (continuous_integrable h hg),
    ←Real.norm_eq_abs]
  have hs : ∀ᵐ x ∂μ, ‖f x-g x‖≤ε := h.mono fun x hx =>
    by rw [Real.norm_eq_abs];exact hfg x hx
  exact (norm_integral_le_of_norm_le_const hs).trans (by simp)

variable {X : Type*} [PseudoMetricSpace X] {K : Set X} {f : X → ℂ → ℝ}

theorem uniform (hp : ∀ i, (Q i).Nonempty) (hb : ∀ i, ∀ z ∈ Q i, ‖z‖ ≤ B)
    (hl : EmpiricalLimit Q μ) (hk : IsCompact K)
    (hf : Continuous (Function.uncurry f)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in atTop, ∀ y∈K, |average (Q i).card (Q i) (f y) - ∫ x, f y x ∂μ| < ε := by
  have hc (y : X) : Continuous (f y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have he : 0 < ε/4 := by positivity
  have ht := (hk.prod (isCompact_closedBall (0:ℂ) B)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp ht (ε/4) he
  obtain ⟨T,hT,ht,hcover⟩ := hk.finite_cover_balls hδ
  have h₀ : ∀ᶠ i in atTop, ∀ y∈T, |average (Q i).card (Q i) (f y) - ∫ x, f y x ∂μ|<ε/4 := by
    apply (eventually_all_finite ht).mpr
    intro y _
    simpa only [Real.dist_eq,Frost.average] using Metric.tendsto_nhds.mp (real_empirical_limit hl (f y) (hc y)) _ he
  filter_upwards [h₀] with i hm
  have hn : (0:ℝ) < (Q i).card := by exact_mod_cast card_pos.mpr (hp i)
  intro y hy
  obtain ⟨z,hz,hb'⟩ := Set.mem_iUnion₂.mp (hcover hy)
  have hz' : dist y z < δ := hb'
  have hd (x : ℂ) (hx : ‖x‖≤B) : |f y x-f z x|≤ε/4 := by
    have hw : x∈Metric.closedBall (0:ℂ) B := by simpa using hx
    have hs := hu (y,x) ⟨hy,hw⟩ (z,x) ⟨hT hz,hw⟩
      (by rw [Prod.dist_eq];exact max_lt hz' (by simpa using hδ))
    exact (Real.dist_eq _ _ ▸ hs).le
  have h₁ := average_error hn (le_refl _) he.le (fun x hx => hd x (hb i x hx))
  have h₂ := hm z hz
  have h₃ := test_error (bounded hp hb hl) (hc y) (hc z) he.le hd
  rw [abs_le] at h₁ h₃
  rw [abs_lt] at h₂ ⊢
  constructor <;> linarith

end BandGap.Tint

end Directions
