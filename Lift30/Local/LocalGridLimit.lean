module

public import Lift30.Local.LocalConcrete
public import Lift30.Local.LocalBounds
/-!
# Adding particle marks to a local weak limit

In a fixed macroscopic window, each joint test is decoupled by the
countable hat family. Compact support in the rank coordinates then
gives the same conclusion on the growing square of radius N².
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {ι X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace (X × X)]
    [MetricSpace Z] {l : Filter ι} {N : ι → ℕ} {c : ℕ → X}
    {ν : Measure (X × X)} [IsFiniteMeasure ν]
    {z : ι → ℤ → ℤ → Z} {m : ℤ → ℤ → X × X} {a : ℤ → ℤ → ℝ}
    {G : ((ℝ × ℝ) × Z) × (X × X) → ℝ}

def gridSum (N : ι → ℕ) (z : ι → ℤ → ℤ → Z) (k : ι) (ψ : (ℝ × ℝ) × Z → ℝ) : ℝ :=
  squareMean (N k) (N k) (fun i j => ψ (gridMark N z k i j))

def markedSum (N : ι → ℕ) (z : ι → ℤ → ℤ → Z)
    (m : ℤ → ℤ → X × X) (a : ℤ → ℤ → ℝ) (k : ι)
    (G : ((ℝ × ℝ) × Z) × (X × X) → ℝ) : ℝ :=
  squareMean (N k) (N k) (fun i j => a i j*G (gridMark N z k i j,m i j))

omit [BorelSpace (X × X)] [IsFiniteMeasure ν] in
theorem large_gap_bound (ν : Measure (X × X)) (hk : HasCompactSupport G) :
    ∃ R : ℕ, ∀ k, 0 < N k → ∀ i j, markGap ν G (gridMark N z k) m a i j ≠ 0 →
      i ∈ intWindow R (N k) ∧ j ∈ intWindow R (N k) := by
  have hc : IsCompact (tsupport G) := hk
  obtain ⟨A,hA⟩ := hc.bddAbove_image continuous_fst.fst.fst.abs.continuousOn
  obtain ⟨B,hB⟩ := hc.bddAbove_image continuous_fst.fst.snd.abs.continuousOn
  obtain ⟨R,hR⟩ := exists_nat_gt (max A B)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hR
  refine ⟨R,fun k hn i j hne => ?_⟩
  have hex : ∃ x, G (gridMark N z k i j,x) ≠ 0 := by
    by_contra! h
    apply hne
    rw [markGap,h,mul_zero,markIntegral_zero ν h,sub_zero]
  obtain ⟨x,hx⟩ := hex
  have hp : (gridMark N z k i j,x) ∈ tsupport G := subset_tsupport G hx
  rw [intWindow_mem,intWindow_mem]
  exact ⟨abs_le_of_normalized hn ((hA (mem_image_of_mem _ hp)).trans ha.le),
    abs_le_of_normalized hn ((hB (mem_image_of_mem _ hp)).trans hb.le)⟩

theorem markedSum_decouple (hc : DenseRange c) (ht : Tendsto N l atTop)
    (ha : ∀ i j, |a i j| ≤ 1)
    (hh : ∀ R, HatCancellation c ν l N R (gridMark N z) m a)
    (hg : Continuous G) (hk : HasCompactSupport G) :
    Tendsto (fun k => markedSum N z m a k G-gridSum N z k (markIntegral ν G)) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := large_gap_bound (N := N) (z := z) (m := m) (a := a) ν hk
  refine ((hh R).compact hc ht ha hg hk).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop R)]
    with k hn hlarge
  rw [markedSum,gridSum,squareMean_sub]
  change squareMean R (N k) _ = squareMean (N k) (N k)
    (markGap ν G (gridMark N z k) m a)
  have hsub : intWindow R (N k) ⊆ intWindow (N k) (N k) := by
    intro i hi
    rw [intWindow_mem] at hi ⊢
    exact hi.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlarge) (Nat.cast_nonneg _))
  unfold squareMean
  apply congrArg (fun x : ℝ => x/(N k:ℝ)^2)
  apply Finset.sum_subset (Finset.product_subset_product hsub hsub)
  intro p _ hp
  by_contra h
  exact hp (Finset.mem_product.mpr (hR k hn _ _ h))

variable [MeasurableSpace Z] {K : ℝ × ℝ → Measure Z}

def GridLimit (l : Filter ι) (N : ι → ℕ) (z : ι → ℤ → ℤ → Z)
    (K : ℝ × ℝ → Measure Z) : Prop :=
  ∀ ψ : (ℝ × ℝ) × Z → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ u, 0 ≤ ψ u) →
    Tendsto (fun k => ENNReal.ofReal (gridSum N z k ψ)) l
      (𝓝 (∫⁻ r, ∫⁻ x, ENNReal.ofReal (ψ (r,x)) ∂K r ∂rankPlane))

theorem ofReal_tendsto_of_sub {a b : ι → ℝ} {v : ENNReal}
    (h : Tendsto (fun k => a k-b k) l (𝓝 0))
    (hb : Tendsto (fun k => ENNReal.ofReal (b k)) l (𝓝 v)) :
    Tendsto (fun k => ENNReal.ofReal (a k)) l (𝓝 v) := by
  have h₁ := hb.add (ENNReal.tendsto_ofReal h)
  rw [ENNReal.ofReal_zero,add_zero] at h₁
  have h₂ := ENNReal.tendsto_ofReal h.neg
  rw [neg_zero,ENNReal.ofReal_zero] at h₂
  have h₃ := ENNReal.Tendsto.sub hb h₂ (Or.inr (by norm_num))
  rw [tsub_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₃ h₁ (fun k => ?_) (fun k => ?_)
  · rw [neg_sub,tsub_le_iff_right]
    simpa only [add_sub_cancel] using ENNReal.ofReal_add_le (p := a k) (q := b k-a k)
  simpa only [add_sub_cancel] using ENNReal.ofReal_add_le (p := b k) (q := a k-b k)

theorem GridLimit.marked (h : GridLimit l N z K) (hc : DenseRange c)
    (ht : Tendsto N l atTop) (ha : ∀ i j, |a i j| ≤ 1)
    (hh : ∀ R, HatCancellation c ν l N R (gridMark N z) m a)
    (hg : Continuous G) (hk : HasCompactSupport G) (hp : ∀ u, 0 ≤ G u) :
    Tendsto (fun k => ENNReal.ofReal (markedSum N z m a k G)) l
      (𝓝 (∫⁻ r, ∫⁻ y, ∫⁻ x, ENNReal.ofReal (G ((r,y),x)) ∂ν ∂K r ∂rankPlane)) := by
  have he (u : (ℝ × ℝ) × Z) : ENNReal.ofReal (markIntegral ν G u) =
      ∫⁻ x, ENNReal.ofReal (G (u,x)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_mark_section ν hg hk u)
      (ae_of_all _ (fun _ => hp _))
  have ht' := h (markIntegral ν G) (continuous_markIntegral ν hg hk)
    (compact_markIntegral ν hk) (fun _ => integral_nonneg (fun _ => hp _))
  simp_rw [he] at ht'
  exact ofReal_tendsto_of_sub (markedSum_decouple hc ht ha hh hg hk) ht'

end Directions.BandGap.Lift
