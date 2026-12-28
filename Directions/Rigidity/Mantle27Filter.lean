module

public import Directions.Rigidity.Mantle27Continuity

/-!
# Restricting a power-controlled sample to a continuity mask
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {ι : Type*} {l : Filter ι} {P A : ι → Finset ℂ}
  {μ : Measure ℂ} [IsFiniteMeasure μ] {C α B M : ℝ}
  {σ : Measure ℝ} [IsFiniteMeasure σ] {K H R a : ℝ} {U V : Set ℝ}

open Frost
variable {S : Set ℂ} {f : ℂ → ℝ} {c : ℝ}

omit [IsFiniteMeasure μ] in
theorem ContinuityMask.majorant (hs : ContinuityMask μ S)
    (hf : Continuous f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hc : (∫ x in S, f x ∂μ) < c) :
    ∃ g : ℂ → ℝ, Continuous g ∧ S.indicator f ≤ g ∧ (∫ x, g x ∂μ) < c := by
  have hδ (n : ℕ) : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  let g := fun (n : ℕ) (x : ℂ) => f x * (thickenedIndicator (hδ n) S x : ℝ)
  have hg (n : ℕ) : Continuous (g n) :=
    hf.mul (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) S).continuous)
  have ht := thickenedIndicator_tendsto_indicator_closure hδ
    tendsto_one_div_add_atTop_nhds_zero_nat S
  have h : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ)) := by
    rw [← integral_indicator hs.measurable]
    apply tendsto_integral_of_dominated_convergence f
      (fun n => (hg n).aestronglyMeasurable) hi
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn x) (NNReal.coe_nonneg _))]
      exact mul_le_of_le_one_right (hn x) (NNReal.coe_le_one.mpr (thickenedIndicator_le_one _ S x))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs.null] with x hx
    have ht' := (NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.mp ht x)
    have hh : x ∈ closure S ↔ x ∈ S := by
      refine ⟨fun hu => ?_,fun hu => subset_closure hu⟩
      by_contra he
      exact hx ⟨hu,fun hy => he (interior_subset hy)⟩
    have he : f x * NNReal.toReal ((closure S).indicator (fun _ => (1:NNReal)) x) = S.indicator f x := by
      by_cases hx : x ∈ S <;> simp [indicator,hh,hx]
    rw [← he]
    exact tendsto_const_nhds.mul ht'
  obtain ⟨n,hn'⟩ := (h.eventually (gt_mem_nhds hc)).exists
  refine ⟨g n,hg n,fun x => ?_,hn'⟩
  by_cases hx : x ∈ S
  · simp only [g,indicator_of_mem hx,thickenedIndicator_one _ S hx,NNReal.coe_one,mul_one,le_refl]
  rw [indicator_of_notMem hx]
  exact mul_nonneg (hn x) (NNReal.coe_nonneg _)

theorem cloud_filter_upper (h : Cloud l P A μ C α B) (hs : ContinuityMask μ S)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hc : (∫ x in S, f x ∂μ) < c) :
    ∀ᶠ i in l, Frost.average (P i).card ((A i).filter (· ∈ S)) f < c := by
  obtain ⟨g,hg,hm,ht⟩ := hs.majorant hf (continuous_integrable h.compact hf) hn hc
  filter_upwards [(h.weak _ hg).eventually (gt_mem_nhds ht)] with i hi
  apply lt_of_le_of_lt _ hi
  rw [Frost.average,Frost.average,Finset.sum_filter]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hm x) (by positivity)

theorem average_filter_pair (n : ℕ) (Q : Finset ℂ) (S T : Set ℂ) (ht : T = Sᶜ) (f : ℂ → ℝ) :
    Frost.average n (Q.filter (· ∈ S)) f + Frost.average n (Q.filter (· ∈ T)) f =
      Frost.average n Q f := by
  rw [Frost.average,Frost.average,Frost.average,← add_div,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [ht,hx]

theorem cloud_filter_positive (h : Cloud l P A μ C α B) (hs : ContinuityMask μ S)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    Tendsto (fun i => Frost.average (P i).card ((A i).filter (· ∈ S)) f) l
      (𝓝 (∫ x in S, f x ∂μ)) := by
  refine tendsto_order.mpr ⟨?_,fun _ => cloud_filter_upper h hs hf hn⟩
  intro c hc
  obtain ⟨ε,hε,he⟩ := exists_between hc
  have hu : (∫ x in Sᶜ, f x ∂μ) < (∫ x, f x ∂μ) - ε := by
    rw [← integral_add_compl hs.measurable (continuous_integrable h.compact hf)]
    linarith
  have hl : (∫ x, f x ∂μ) - ε + c < (∫ x, f x ∂μ) := by linarith
  filter_upwards [(h.weak f hf).eventually (lt_mem_nhds hl),cloud_filter_upper h hs.compl hf hn hu]
    with i hi hj
  have heq := average_filter_pair (P i).card (A i) S Sᶜ rfl f
  rw [← heq] at hi
  exact lt_of_not_ge (fun h' => (not_le.mpr hi) ((add_le_add h' hj.le).trans_eq (add_comm ..)))

theorem cloud_filter (h : Cloud l P A μ C α B) (hs : ContinuityMask μ S) :
    Cloud l P (fun i => (A i).filter (· ∈ S)) (μ.restrict S) C α B := by
  refine ⟨h.pos,h.exponent,h.size,h.sub.mono fun _ hi => (Finset.filter_subset ..).trans hi,
    h.count,h.bound,ae_restrict_of_ae h.compact,?_⟩
  intro f hf
  have h₁ := cloud_filter_positive h hs (hf.add hf.abs)
    (fun x => neg_le_iff_add_nonneg'.mp (neg_le_abs (f x)))
  have h₂ := cloud_filter_positive h hs hf.abs (fun _ => abs_nonneg _)
  have hi := continuous_integrable h.compact hf
  have ht := h₁.sub h₂
  simp only [Frost.average,Pi.add_apply,Finset.sum_add_distrib,add_div,add_sub_cancel_right,
    integral_add hi.integrableOn hi.abs.integrableOn] at ht
  exact ht

end Directions.Mantle
