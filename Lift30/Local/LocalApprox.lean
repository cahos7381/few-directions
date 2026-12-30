module

public import Lift30.Local.LocalHats
/-!
# Uniform approximation in the particle marks

Each coefficient is a section of the original compact test, so the
rank window needed by all approximants is the same. The mark space
itself need not be compact.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {U X : Type*} [MetricSpace U] [MetricSpace X] {c : ℕ → X}
    {G : U × (X × X) → ℝ}

def hatApprox (c : ℕ → X) (n m : ℕ) (G : U × (X × X) → ℝ)
    (z : U × (X × X)) : ℝ :=
  ∑ p ∈ hatSquare m, G (z.1,(c p.1,c p.2))*pairHat c n p z.2

theorem hatApprox_uniform (hc : DenseRange c) (hg : Continuous G)
    (hk : HasCompactSupport G) {ε : ℝ} (hε : 0 < ε) :
    ∃ n m : ℕ, ∀ z, |G z-hatApprox c n m G z| ≤ ε := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (hk.uniformContinuous_of_continuous hg) ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  have hcompact : IsCompact (tsupport G) := hk
  obtain ⟨m,hm⟩ := pairHat_cover hc (hcompact.image continuous_snd) n
  refine ⟨n,m,fun z => ?_⟩
  have he : G z = ∑ p ∈ hatSquare m, G z*pairHat c n p z.2 := by
    rw [← Finset.mul_sum]
    by_cases hz : G z = 0
    · rw [hz,zero_mul]
    rw [hm _ (mem_image_of_mem Prod.snd (subset_tsupport G hz)),mul_one]
  unfold hatApprox
  rw [he,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ (mul_le_of_le_one_right hε.le (pairHat_sum_le c n m z.2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [← sub_mul,abs_mul,abs_of_nonneg (pairHat_nonneg _ _ _ _)]
  by_cases hz : pairHat c n p z.2 = 0
  · rw [hz,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (pairHat_nonneg _ _ _ _)
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hmod
  rw [Prod.dist_eq,dist_self]
  exact max_lt hδ ((pairHat_dist hz).trans hn)

theorem compact_test_section (hk : HasCompactSupport G) (x : X × X) :
    HasCompactSupport (fun u => G (u,x)) := by
  have hcompact : IsCompact (tsupport G) := hk
  exact HasCompactSupport.of_support_subset_isCompact (hcompact.image continuous_fst)
    (fun u hu => mem_image_of_mem Prod.fst (subset_tsupport G (show G (u,x) ≠ 0 from hu)))

variable [MeasurableSpace X] [BorelSpace (X × X)] (ν : Measure (X × X))

def markIntegral (G : U × (X × X) → ℝ) (u : U) : ℝ := ∫ x, G (u,x) ∂ν

omit [MetricSpace U] [MetricSpace X] [BorelSpace (X × X)] in
theorem markIntegral_zero {u : U} (hz : ∀ x, G (u,x) = 0) : markIntegral ν G u = 0 := by
  simp only [markIntegral,hz,integral_zero]

omit [BorelSpace (X × X)] in
theorem compact_markIntegral (hk : HasCompactSupport G) :
    HasCompactSupport (markIntegral ν G) := by
  have hcompact : IsCompact (tsupport G) := hk
  apply HasCompactSupport.of_support_subset_isCompact (hcompact.image continuous_fst)
  intro u hu
  by_contra h
  apply hu
  apply markIntegral_zero
  intro x
  by_contra hx
  exact h (mem_image_of_mem Prod.fst (subset_tsupport G hx))

variable [IsFiniteMeasure ν]

theorem integrable_mark_section (hg : Continuous G) (hk : HasCompactSupport G) (u : U) :
    Integrable (fun x => G (u,x)) ν := by
  obtain ⟨B,_,hb⟩ := (hk.isCompact_range hg).isBounded.exists_pos_norm_le
  have hcont : Continuous (fun x => G (u,x)) := hg.comp (continuous_const.prodMk continuous_id)
  exact Integrable.of_bound hcont.aestronglyMeasurable B
    (ae_of_all _ (fun x => hb _ (mem_range_self (u,x))))

theorem continuous_markIntegral (hg : Continuous G) (hk : HasCompactSupport G) :
    Continuous (markIntegral ν G) := by
  obtain ⟨B,_,hb⟩ := (hk.isCompact_range hg).isBounded.exists_pos_norm_le
  exact continuous_of_dominated (F := fun u x => G (u,x)) (μ := ν)
    (fun u => (integrable_mark_section ν hg hk u).aestronglyMeasurable)
    (fun u => ae_of_all _ (fun x => hb _ (mem_range_self (u,x))))
    (integrable_const B) (ae_of_all _ (fun x => hg.comp (continuous_id.prodMk continuous_const)))

theorem integrable_pairHat (c : ℕ → X) (n : ℕ) (p : ℕ × ℕ) :
    Integrable (pairHat c n p) ν :=
  Integrable.of_bound (continuous_pairHat c n p).aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using pairHat_bound c n p x)

omit [MetricSpace U] in
theorem integrable_hatApprox (c : ℕ → X) (n m : ℕ) (G : U × (X × X) → ℝ) (u : U) :
    Integrable (fun x => hatApprox c n m G (u,x)) ν :=
  integrable_finsetSum (hatSquare m) (fun p _ =>
    (integrable_pairHat ν c n p).const_mul (G (u,(c p.1,c p.2))))

omit [MetricSpace U] in
theorem markIntegral_hatApprox (c : ℕ → X) (n m : ℕ) (G : U × (X × X) → ℝ) (u : U) :
    markIntegral ν (hatApprox c n m G) u =
    ∑ p ∈ hatSquare m, G (u,(c p.1,c p.2))*(∫ x, pairHat c n p x ∂ν) := by
  unfold markIntegral hatApprox
  rw [integral_finsetSum _ (f := fun p x => G (u,(c p.1,c p.2))*pairHat c n p x)
    (fun p _ => (integrable_pairHat ν c n p).const_mul _)]
  simp only [integral_const_mul]

theorem markIntegral_error (hg : Continuous G) (hk : HasCompactSupport G) {n m : ℕ} {ε : ℝ}
    (he : ∀ z, |G z-hatApprox c n m G z| ≤ ε) (u : U) :
    |markIntegral ν G u-markIntegral ν (hatApprox c n m G) u| ≤ ε*ν.real univ := by
  rw [markIntegral,markIntegral,← integral_sub (integrable_mark_section ν hg hk u)
    (integrable_hatApprox ν c n m G u),← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using he (u,x))

end Directions.BandGap.Lift
