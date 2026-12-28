module

public import Directions.Rigidity.Mantle27AngleLaw

/-!
# Full right limits of angular pairings and marginal bounds
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s C : ℝ} {𝒜 : Set (Set ℂ)} {R : (ℂ → ℝ) → ℂ → ℝ} {f g : ℂ → ℝ}
  {t : ℕ → ℝ}

theorem tendsto_right_pos {a : ℝ} {F : ℝ → ℝ}
    (h : ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → Tendsto t atTop (𝓝[>] 0) →
      Tendsto (F ∘ t) atTop (𝓝 a)) : Tendsto F (𝓝[>] 0) (𝓝 a) := by
  apply tendsto_of_seq_tendsto
  intro u hu
  let t := fun n => if 0 < u n then u n else 1
  have ht : ∀ n, 0 < t n := fun n => by unfold t; split <;> first | assumption | exact zero_lt_one
  have he : t =ᶠ[atTop] u :=
    (hu.eventually self_mem_nhdsWithin).mono fun _ hn => ite_eq_left hn
  apply (h t ht (hu.congr' he.symm)).congr'
  exact he.mono fun _ hn => congrArg F hn

theorem AngularData.pair (h : AngularData μ s C 𝒜 R) (hf : Fraction μ f) (hg : Fraction μ g) :
    Tendsto (fun a => interact μ (edgeKernel s a) f g) (𝓝[>] 0) (𝓝 (rowPair μ C R f g)) ∧
      Tendsto (fun a => interact μ (boxEdge s a) f g) (𝓝[>] 0) (𝓝 (rowPair μ C R f g)) := by
  have hw : WeakTests μ (fun _ => f) f := fun _ _ => tendsto_const_nhds
  exact ⟨tendsto_right_pos fun _ hp ht =>
    (h.view.limits hp ht).1.pair h.means (fun _ => hf) hf hg hw,
    tendsto_right_pos fun _ hp ht =>
    (h.view.limits hp ht).2.pair h.means (fun _ => hf) hf hg hw⟩

theorem AngularData.strong_limit (h : AngularData μ s C 𝒜 R) (hf : Fraction μ f) :
    Tendsto (fun a => ∫ p, ‖potential μ (edgeKernel s a) f p - response C R f p‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun a => ∫ p, ‖potential μ (boxEdge s a) f p - response C R f p‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) :=
  ⟨tendsto_right_pos fun _ hp ht => (h.strong hf hp ht).1.convergence,
    tendsto_right_pos fun _ hp ht => (h.strong hf hp ht).2.convergence⟩

theorem AngularData.nonneg (h : AngularData μ s C 𝒜 R) (hf : Fraction μ f) (hg : Fraction μ g) :
    0 ≤ rowPair μ C R f g := by
  apply ge_of_tendsto (h.pair hf hg).1
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact interact_nonneg (ae_of_all _ (fun _ => edgeKernel_nonneg ha _ _ _)) hf hg

theorem AngularData.bound {L : ℝ} (h : AngularData μ s C 𝒜 R)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L)
    (hf : Fraction μ f) (hg : Fraction μ g) :
    rowPair μ C R f g ≤ L * ∫ p, f p ∂μ := by
  apply le_of_tendsto_of_tendsto (h.pair hf hg).2 (hs.limit.mul_const _)
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hi := (h.view.bounded a ha).2.integrable
  rw [interact_eq_potential hi hf.box hg.box,← integral_const_mul]
  apply integral_mono_ae (hf.box.integrable_prod (integrable_potential hi hg.box))
    (hf.integrable.const_mul _)
  filter_upwards [hv,hf.nonneg,hi.prod_right_ae] with p hp hx hy
  apply mul_le_mul_of_nonneg_right _ hx
  have he := boxEdge_value (μ := μ) s a MeasurableSet.univ p
  simp only [potential,mark,indicator_univ,mul_one] at he
  refine le_trans (integral_mono_ae (hg.box.integrable_prod hy) hy ?_) (he.trans_le ?_)
  · filter_upwards [hg.valid] with q hq
    exact mul_le_of_le_one_right ((h.view.bounded a ha).2.nonneg p q) hq.2
  unfold boxMean
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) (hp _))
    (mul_nonneg (by norm_num) (le_of_lt ha))

end Directions.Mantle
