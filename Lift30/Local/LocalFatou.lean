module

public import Lift30.Local.LocalSliding

/-!
# One sample-dependent subsequence for countably many block tests

The block length is fixed before the spatial window grows. We only
need a uniform first-moment estimate per test, and no pointwise
ergodic theorem for the block residuals.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem fatou_bounded_subsequence {g : ℕ → Ω → ENNReal}
    (hm : ∀ n, Measurable (g n)) {C : ENNReal} (hc : C ≠ ⊤)
    (h : ∀ n, (∫⁻ ω, g n ω ∂μ) ≤ C) :
    ∀ᵐ ω ∂μ, ∃ (s : ℕ → ℕ) (B : ENNReal), StrictMono s ∧ B ≠ ⊤ ∧ ∀ n, g (s n) ω ≤ B := by
  have hh := (lintegral_liminf_le (μ := μ) (u := atTop) hm).trans
    (liminf_le_of_frequently_le (Eventually.of_forall h).frequently)
  filter_upwards [ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top hc hh)] with ω hω
  obtain ⟨B,hB,hfin⟩ := exists_between hω
  obtain ⟨s,hs,hbound⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hB))
  exact ⟨s,B,hs,hfin.ne,fun n => (hbound n).le⟩

theorem fatou_test_subsequence {f : ℕ → ℕ → ℕ → Ω → ℝ}
    (hm : ∀ k H n, Measurable (f k H n))
    (h : ∀ (k : ℕ) (δ : ENNReal), 0 < δ → ∃ H : ℕ, 0 < H ∧
      ∀ n, (∫⁻ ω, ENNReal.ofReal (f k H n ω) ∂μ) ≤ δ) :
    ∀ᵐ ω ∂μ, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ n, f k H (s n) ω < ε := by
  let a (j : ℕ) := (1/2:ENNReal)^j
  have hp (j : ℕ) : a j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn (j : ℕ) : a j ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  choose H hH he using (fun j => h (Nat.unpair j).1 (a j*a j) (ENNReal.mul_pos (hp j) (hp j)))
  let u (j n : ℕ) (ω : Ω) := (a j)⁻¹ * ENNReal.ofReal (f (Nat.unpair j).1 (H j) n ω)
  have hu (j n : ℕ) : Measurable (u j n) := (hm _ _ _).ennreal_ofReal.const_mul _
  let g (n : ℕ) (ω : Ω) := ∑' j, u j n ω
  have hg (n : ℕ) : Measurable (g n) := Measurable.tsum (fun j => hu j n)
  have hi (n : ℕ) : (∫⁻ ω, g n ω ∂μ) ≤ ∑' j, a j := by
    unfold g
    rw [lintegral_tsum (f := fun j => u j n) (fun j => (hu j n).aemeasurable)]
    apply tsum_le_tsum
    intro j
    dsimp only [u]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hp j))]
    exact (ENNReal.inv_mul_le_iff (hp j) (hn j)).mpr (he j n)
  have hc : (∑' j, a j) ≠ ⊤ := by
    unfold a
    rw [ENNReal.tsum_geometric,ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (by norm_num : (1/2:ENNReal) < 1)).ne'
  filter_upwards [fatou_bounded_subsequence hg hc hi] with ω hω
  obtain ⟨s,B,hs,hB,hbound⟩ := hω
  refine ⟨s,hs,fun k ε hε => ?_⟩
  have ht := ENNReal.Tendsto.const_mul (a := B)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ENNReal) < 1))
    (Or.inr hB)
  rw [mul_zero] at ht
  obtain ⟨m,hsmall⟩ := eventually_atTop.mp (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))
  let j := Nat.pair k m
  refine ⟨H j,hH j,fun n => ?_⟩
  have h₁ : u j (s n) ω ≤ B := (le_tsum (fun i => u i (s n) ω) j).trans (hbound n)
  have h₂ := (ENNReal.inv_mul_le_iff (hp j) (hn j)).mp h₁
  rw [show (Nat.unpair j).1 = k by simp only [j,Nat.unpair_pair],mul_comm] at h₂
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (h₂.trans_lt (hsmall j (Nat.right_le_pair _ _)))

end Directions.BandGap.Lift
