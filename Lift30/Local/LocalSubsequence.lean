module

public import Lift30.Local.LocalMatch

/-!
# A deterministic subsequence for countably many nonnegative errors

Small expectations yield one subsequence giving almost sure convergence
for every error in the family. No independence or mixing is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem increasing_selection {P : ℕ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ m in atTop, P n m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧ ∀ n, P n (s n) := by
  choose a ha using (fun n => eventually_atTop.mp (h n))
  let s (n : ℕ) := 1+n+∑ k ∈ Finset.range (n+1), a k
  refine ⟨s,strictMono_nat_of_lt_succ ?_,fun n => by unfold s; omega,fun n => ha n _ ?_⟩
  · intro n
    unfold s
    rw [Finset.sum_range_succ _ (n+1)]
    omega
  have hh := Finset.single_le_sum (f := a) (s := Finset.range (n+1))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  unfold s
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem summable_errors {f : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (hn : ∀ n ω, 0 ≤ f n ω)
    (h : ∀ n, (∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) ≤ (1/2:ENNReal)^n) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hh : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hm n).ennreal_ofReal.aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (g := fun n : ℕ => (1/2:ENNReal)^n) h)
    rw [ENNReal.tsum_geometric,ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num : (1/2:ENNReal) < 1)).ne'
  have ht := ae_lt_top (Measurable.tsum (fun n => (hm n).ennreal_ofReal)) hh
  filter_upwards [ht] with ω hω
  have hs := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero
  simpa only [ENNReal.toReal_ofReal (hn _ _)] using hs

theorem countable_error_subsequence {f : ℕ → ℕ → Ω → ℝ}
    (hm : ∀ r n, Measurable (f r n)) (hn : ∀ r n ω, 0 ≤ f r n ω)
    (h : ∀ r, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (f r n ω) ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      ∀ᵐ ω ∂μ, ∀ r, Tendsto (fun n => f r (s n) ω) atTop (𝓝 0) := by
  let g (r n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (r+1), f i n ω
  have hg (r : ℕ) : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (g r n ω) ∂μ) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (g r n ω) ∂μ) =
        ∑ i ∈ Finset.range (r+1), ∫⁻ ω, ENNReal.ofReal (f i n ω) ∂μ := by
      rw [← lintegral_finsetSum _ (f := fun i ω => ENNReal.ofReal (f i n ω))
        (fun i _ => (hm i n).ennreal_ofReal)]
      exact lintegral_congr_ae (ae_of_all _ (fun ω => ENNReal.ofReal_sum_of_nonneg
        (fun i _ => hn i n ω)))
    simp_rw [he]
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range (r+1)) (fun i _ => h i))
  obtain ⟨s,hs,hp,he⟩ := increasing_selection
    (P := fun r n => (∫⁻ ω, ENNReal.ofReal (g r n ω) ∂μ) < (1/2:ENNReal)^r)
    (fun r => (hg r).eventually_lt_const (pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))))
  refine ⟨s,hs,hp,?_⟩
  have hlim := summable_errors (f := fun n => g n (s n))
    (fun n => Finset.measurable_sum _ (fun i _ => hm i _))
    (fun n ω => Finset.sum_nonneg (fun i _ => hn i _ ω)) (fun n => (he n).le)
  filter_upwards [hlim] with ω hω
  intro r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
    (Eventually.of_forall (fun n => hn r _ ω)) ?_
  filter_upwards [eventually_ge_atTop r] with n hr
  exact Finset.single_le_sum (f := fun i => f i (s n) ω) (fun i _ => hn i _ ω)
    (Finset.mem_range.mpr (show r < n+1 from Nat.lt_succ_of_le hr))

end Directions.BandGap.Lift
