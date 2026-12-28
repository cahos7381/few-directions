module

public import Directions.Classification.Escape28Angles

/-!
# Positive-mass sets of transverse partners where all slope windows have bounded density
-/

@[expose] public section
noncomputable section
open Finset Complex MeasureTheory Filter Metric
open scoped Classical ComplexConjugate Topology ENNReal

namespace Directions.BandGap.Escape28

variable {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ]
variable {μ : Measure ℂ} [IsProbabilityMeasure μ]
variable {p q : ℂ} {v r δ : ℝ}

def regularAngles (γ : Measure ℝ) (n : ℕ) : Set ℝ :=
  {v | |v| ≤ (n:ℝ) ∧ ∀ r : PosRat, window γ v (ratVal r) ≤ n * ratVal r}

omit [IsFiniteMeasure γ] [NullSingletonClass γ] in
theorem regularAngles_mono (γ : Measure ℝ) : Monotone (regularAngles γ) := by
  intro n m h v hv
  have h' : (n:ℝ) ≤ m := by exact_mod_cast h
  exact ⟨hv.1.trans h',fun r => (hv.2 r).trans (mul_le_mul_of_nonneg_right h' r.property.le)⟩

theorem regularAngles_measurable (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ] (n : ℕ) :
    MeasurableSet (regularAngles γ n) := by
  simp only [regularAngles,Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_le (show Measurable (fun x : ℝ => |x|) by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun r => measurableSet_le (window_measurable γ _) measurable_const)

omit [NullSingletonClass γ] in
theorem regularAngles_full (hd : FiniteAngleDensity γ v) :
    ∃ n, v ∈ regularAngles γ n := by
  obtain ⟨C,hC,h₁⟩ := hd
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
  obtain ⟨n,hn⟩ := exists_nat_gt (max |v| (max C (γ.real Set.univ / δ)))
  obtain ⟨hv,hh⟩ := max_lt_iff.mp hn
  obtain ⟨hc,ht⟩ := max_lt_iff.mp hh
  refine ⟨n,hv.le,fun r => ?_⟩
  have hr : 0 < ratVal r := r.property
  rcases lt_or_ge (ratVal r) δ with h|h
  · exact (hu (show ratVal r ∈ Set.Ioo (0:ℝ) δ from ⟨hr,h⟩)).trans
      (mul_le_mul_of_nonneg_right hc.le hr.le)
  have hm : window γ v (ratVal r) ≤ γ.real Set.univ := measureReal_mono (Set.subset_univ _)
  exact hm.trans (((div_lt_iff₀ hδ).mp ht).le.trans
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)))

theorem regularAngles_estimate {n : ℕ} (h : v ∈ regularAngles γ n) (hr : 0 < r) :
    window γ v r ≤ n*r := by
  by_contra! hbad
  have h₁ := window_right γ v r
  have h₂ : Tendsto (fun t : ℝ => (n:ℝ)*t) (𝓝[>] r) (𝓝 ((n:ℝ)*r)) :=
    ((continuous_const.mul continuous_id).continuousWithinAt)
  have hh := (h₁.sub h₂).eventually_const_lt (sub_pos.mpr hbad)
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hδ
  exact (h.2 ⟨t,hr.trans ht⟩).not_gt (sub_pos.mp
    (he (show (t:ℝ) ∈ Set.Ioo r δ from ⟨ht,ht'⟩)))

theorem regularAngles_large (ha : γ ≪ volume) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ n, γ (regularAngles γ n)ᶜ < ε := by
  have hall := ha.ae_le (finite_angle_density_ae γ)
  have hz : γ (⋂ n, (regularAngles γ n)ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hall)
    intro v hv h
    obtain ⟨n,hn⟩ := regularAngles_full h
    exact Set.mem_iInter.mp hv n hn
  have hm : Antitone (fun n => (regularAngles γ n)ᶜ) :=
    fun _ _ h => Set.compl_subset_compl.mpr (regularAngles_mono γ h)
  have ht := tendsto_measure_iInter_atTop (μ := γ)
    (fun n => (regularAngles_measurable γ n).compl.nullMeasurableSet) hm ⟨0,by finiteness⟩
  rw [hz] at ht
  exact (ht.eventually_lt_const he).exists

theorem distant_regular_angle (hd : XDiffuse μ)
    (hv : ∀ p ∈ live μ, μ.map (slope p) ≤ γ) (ha : γ ≪ volume) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ ∀ p ∈ live μ, ∃ q ∈ live μ,
      2*δ ≤ |q.re-p.re| ∧ slope p q ∈ regularAngles γ n := by
  obtain ⟨x,hx⟩ := (live_ae μ).exists
  obtain ⟨y,hy,hxy⟩ := ((live_ae μ).and (x_ne_ae hd x.re)).exists
  let δ := |y.re-x.re|/6
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) (by norm_num)
  obtain ⟨n,hn⟩ := regularAngles_large ha (lt_min (hx δ hδ) (hy δ hδ))
  refine ⟨δ,n,hδ,fun p hp => ?_⟩
  have he : ∃ z : ℂ, γ (regularAngles γ n)ᶜ < μ (Metric.ball z δ) ∧ 3*δ ≤ |z.re-p.re| := by
    rcases le_or_gt (3*δ) |x.re-p.re| with h|h
    · exact ⟨x,(lt_min_iff.mp hn).1,h⟩
    refine ⟨y,(lt_min_iff.mp hn).2,?_⟩
    have hu := abs_sub_le y.re p.re x.re
    rw [abs_sub_comm p.re x.re] at hu
    unfold δ at *
    linarith
  obtain ⟨z,hz,hzp⟩ := he
  have hs := hv p hp (regularAngles γ n)ᶜ
  rw [Measure.map_apply (slope_measurable p) (regularAngles_measurable γ n).compl] at hs
  have ht : 0 < μ (Metric.ball z δ \ (slope p ⁻¹' (regularAngles γ n)ᶜ)) :=
    lt_of_lt_of_le (tsub_pos_of_lt (hs.trans_lt hz)) le_measure_sdiff
  obtain ⟨q,hq,hq'⟩ := pick_of_ae ht (live_ae μ)
  refine ⟨q,hq',?_,not_not.mp hq.2⟩
  have hqz : |q.re-z.re| < δ := by
    have hi := mem_ball.mp hq.1
    rw [dist_eq_norm] at hi
    exact (abs_re_le_norm (q-z)).trans_lt hi
  have hu := abs_sub_le z.re q.re p.re
  rw [abs_sub_comm z.re q.re] at hu
  linarith

end Directions.BandGap.Escape28
