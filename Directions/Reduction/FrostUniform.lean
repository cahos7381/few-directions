module

public import Directions.Reduction.FrostCloud

/-!
# Uniform convergence of continuous tests in an auxiliary compact parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Frost

open MeasureTheory Filter
open scoped Classical Topology
variable {X : Type*} {C α r t : ℝ}

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {B : ℝ}
  {ι : Type*} {L : Filter ι} {P A : ι → Finset ℂ}

theorem average_error {n : ℕ} {A : Finset ℂ} {f g : ℂ → ℝ}
    (hn : 0<(n:ℝ)) (hc : A.card≤n) {ε : ℝ} (he : 0≤ε)
    (h : ∀ x∈A, |f x-g x|≤ε) : |average n A f-average n A g|≤ε := by
  rw [average,average,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) he

variable [L.NeBot]

omit [IsFiniteMeasure μ] in
theorem Cloud.mass (h : Cloud L P A μ C α B) : μ.real Set.univ ≤ 1 := by
  have hg := h.weak (fun _ => 1) continuous_const
  rw [integral_const,smul_eq_mul,mul_one] at hg
  apply le_of_tendsto hg
  filter_upwards [h.sub,h.card_pos] with i ha hn
  rw [average,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ hn,one_mul]
  exact_mod_cast card_le_card ha

theorem Cloud.test_error (h : Cloud L P A μ C α B) {f g : ℂ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (he : 0≤ε)
    (hfg : ∀ x : ℂ, ‖x‖≤B → |f x-g x|≤ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ|≤ε := by
  rw [←integral_sub (continuous_integrable h.compact hf) (continuous_integrable h.compact hg),
    ←Real.norm_eq_abs]
  have hs : ∀ᵐ x ∂μ, ‖f x-g x‖≤ε := h.compact.mono fun x hx =>
    by rw [Real.norm_eq_abs];exact hfg x hx
  exact (norm_integral_le_of_norm_le_const hs).trans (mul_le_of_le_one_right he h.mass)

variable [PseudoMetricSpace X] {K : Set X} {f : X → ℂ → ℝ}

theorem Cloud.uniform (h : Cloud L P A μ C α B) (hk : IsCompact K)
    (hf : Continuous (Function.uncurry f)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in L, ∀ y∈K, |average (P i).card (A i) (f y) - ∫ x, f y x ∂μ| < ε := by
  have hc (y : X) : Continuous (f y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have he : 0 < ε/4 := by positivity
  have ht := (hk.prod (isCompact_closedBall (0:ℂ) B)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp ht (ε/4) he
  obtain ⟨T,hT,ht,hcover⟩ := hk.finite_cover_balls hδ
  have h₀ : ∀ᶠ i in L, ∀ y∈T, |average (P i).card (A i) (f y) - ∫ x, f y x ∂μ|<ε/4 := by
    apply (eventually_all_finite ht).mpr
    intro y _
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (h.weak (f y) (hc y)) _ he
  filter_upwards [h.sub,h.bound,h.card_pos,h₀] with i ha hb hn hm
  intro y hy
  obtain ⟨z,hz,hb'⟩ := Set.mem_iUnion₂.mp (hcover hy)
  have hz' : dist y z < δ := hb'
  have hd (x : ℂ) (hx : ‖x‖≤B) : |f y x-f z x|≤ε/4 := by
    have hw : x∈Metric.closedBall (0:ℂ) B := by simpa using hx
    have hs := hu (y,x) ⟨hy,hw⟩ (z,x) ⟨hT hz,hw⟩
      (by rw [Prod.dist_eq];exact max_lt hz' (by simpa using hδ))
    exact (Real.dist_eq _ _ ▸ hs).le
  have h₁ := average_error hn (card_le_card ha) he.le (fun x hx => hd x (hb x (ha hx)))
  have h₂ := hm z hz
  have h₃ := h.test_error (hc y) (hc z) he.le hd
  rw [abs_le] at h₁ h₃
  rw [abs_lt] at h₂ ⊢
  constructor <;> linarith

end Frost

end Directions
