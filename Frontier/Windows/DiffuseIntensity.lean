/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.DiffuseCount

/-!
# A sparse velocity class forces all speeds to be distinct
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {I : Type*} {P : Flow Ω}

/-- The cutoff at which the count becomes small may depend on the sample. -/
theorem null_of_rare_visits {E : Set Ω} {f : I → Ω → Ω} (s : ℕ → Finset I)
    (hs : ∀ᶠ n in atTop, 0 < (s n).card) (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (he : MeasurableSet E)
    (h : ∀ᵐ ω ∂μ, ∀ q : ℕ, ∀ᶠ n in atTop, q*#{i ∈ s n | f i ω ∈ E} < (s n).card) :
    μ E = 0 := by
  let F (i : I) := (f i ⁻¹' E).indicator (1 : Ω → ℝ)
  let G (n : ℕ) (ω : Ω) := (∑ i ∈ s n, F i ω) / (s n).card
  have hF (i : I) : Integrable (F i) μ :=
    (integrable_const _).indicator ((hf i).measurable he)
  have hm (i : I) : (∫ x, F i x ∂μ) = μ.real E := by
    unfold F
    rw [integral_indicator_one ((hf i).measurable he),
      (hf i).measureReal_preimage he.nullMeasurableSet]
  have hg (n : ℕ) (ω : Ω) :
      G n ω = (#{i ∈ s n | f i ω ∈ E} : ℝ) / (s n).card := by
    simp [F,G,Set.indicator,sum_boole]
  have hi : Tendsto (fun n => ∫ ω, G n ω ∂μ) atTop (𝓝 (μ.real E)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with n hn
    unfold G
    rw [integral_div,integral_finsetSum _ (fun i _ => hF i)]
    simp only [hm,sum_const,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
  have hz : Tendsto (fun n => ∫ ω, G n ω ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
      ((integrable_finsetSum (s n) fun i _ => hF i).div_const _).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with ω
      rw [hg,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      by_cases h0 : (s n).card = 0
      · simp [h0]
      exact (div_le_one (by positivity : 0 < ((s n).card:ℝ))).mpr
        (by exact_mod_cast card_filter_le _ _)
    filter_upwards [h] with ω hw
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨q,hq⟩ := exists_nat_one_div_lt hε
    filter_upwards [hs,hw (q+1)] with n hn hn'
    rw [hg,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    refine lt_trans ?_ hq
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hn'
  rw [integral_zero] at hz
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (tendsto_nhds_unique hi hz)

theorem Stationary.no_diagram (h : P.Stationary μ) (hi : Integrable P.stepSize μ)
    (hs : ∀ᵐ ω ∂μ, P.Single ω) (hp : ∀ᵐ ω ∂μ, P.HasRayPlots ω)
    (L C : ℕ) : ∀ᵐ ω ∂μ, ¬P.Diagram ω L C := by
  apply (measure_eq_zero_iff_ae_notMem (μ:=μ) (s:={ω | P.Diagram ω L C})).mp
  refine null_of_rare_visits (fun T => range T ×ˢ range T) ?_
    (fun w : ℕ × ℕ => h.root w.1 w.2) (h.measurable_diagram L C) ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [card_product,card_range]
    positivity
  filter_upwards [hs,hp,h.separated hs hi,h.sparse_roots hi,h.tight_together hi hs,h.small_peers]
    with ω hs' hp' he hr ht hm q
  simp only [card_product,card_range,←sq]
  exact HasRayPlots.count (P:=P) (ω:=ω) hp' hs' he hr ht hm L C q

theorem Stationary.diffuse (h : P.Stationary μ) (hi : Integrable P.stepSize μ)
    (hs : ∀ᵐ ω ∂μ, P.Single ω) (hp : ∀ᵐ ω ∂μ, P.HasRayPlots ω) :
    ∀ᵐ ω ∂μ, ¬Injective (P.speed ω) → ∀ i, ¬P.Sparse ω i := by
  have hn (L C : ℕ) (t a : ℤ) :=
    (h.root t a).quasiMeasurePreserving.ae (h.no_diagram hi hs hp L C)
  have hd (t a : ℤ) := (h.root t a).quasiMeasurePreserving.ae (h.drifts hi)
  filter_upwards [hs,h.drifts hi,h.separated hs hi,h.sparse_roots hi,h.finite_swaps hi,h.spread,
    ae_all_iff.mpr (fun t => ae_all_iff.mpr (hd t)),ae_all_iff.mpr fun L =>
      ae_all_iff.mpr fun C => ae_all_iff.mpr fun t => ae_all_iff.mpr (hn L C t)]
    with ω hs' h₁ he hr hf hh h₂ hw hn' i hi'
  obtain ⟨L,C,t,a,hc⟩ := hh.diagram h₁
    (Single.finite_together (P:=P) (ω:=ω) hs' hf) hn' ⟨i,hi'⟩ he hr h₂
  exact hw L C t a hc

end Flow

end Directions.BandGap.Lift.Rank.Wild
