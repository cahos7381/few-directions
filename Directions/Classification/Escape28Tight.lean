module

public import Directions.Classification.Escape28Close
public import Directions.Classification.Escape28Linear

/-!
# A positive density along moving subsets forces mass on their closed limit
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions.BandGap.Escape28

variable {P A : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c Q : ℝ} {K : Set ℂ}

def Captured (A : ℕ → Finset ℂ) (K : Set ℂ) :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ y : ℕ → ℂ, (∀ i, y i ∈ A (φ i)) →
    ∀ z, Tendsto y atTop (𝓝 z) → z ∈ K

theorem Captured.test (ha : Captured A K) (hb : ∀ i, ∀ p ∈ A i, ‖p‖ ≤ B)
    {f : ℂ → ℝ} (hf : Continuous f) (hk : ∀ z ∈ K, f z = 1) :
    ∀ᶠ i in atTop, ∀ x ∈ A i, 1/2 ≤ f x := by
  by_contra h
  have hm := not_eventually.mp h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hm
  push Not at hbad
  choose y hy hy' using hbad
  have hc (i : ℕ) : y i ∈ Metric.closedBall (0:ℂ) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb _ _ (hy i)
  obtain ⟨p,_,ψ,hψ,hp⟩ := (isCompact_closedBall (0:ℂ) B).tendsto_subseq hc
  have hmem := ha (φ ∘ ψ) (hφ.comp hψ) (y ∘ ψ) (fun i => hy (ψ i)) p hp
  have hh := le_of_tendsto ((hf.tendsto _).comp hp)
    (Eventually.of_forall (fun i => (hy' (ψ i)).le))
  rw [hk p hmem] at hh
  norm_num at hh

theorem captured_mass [IsProbabilityMeasure μ] (hp : ∀ i, (P i).Nonempty)
    (he : EmpiricalLimit P μ) (hb : ∀ i, ∀ p ∈ P i, ‖p‖ ≤ B) (hk : IsClosed K)
    (ha : ∀ i, A i ⊆ P i) (hs : Captured A K) (hq : 0 < Q)
    (hm : ∀ i, ((P i).card:ℝ) ≤ Q*(A i).card) :
    1 ≤ 2*Q*μ.real K := by
  apply ge_of_tendsto ((outerTest_limit hk μ).const_mul (2*Q))
  apply Eventually.of_forall
  intro n
  let f := outerTest hk n
  obtain ⟨hf,h₁⟩ := outerTest_unit hk n
  have hn : ∀ z ∈ K, f z = 1 := by
    intro z hz
    simp only [f,outerTest,HasOuterApproxClosed.apprSeq_apply_eq_one hk n hz,NNReal.coe_one]
  have ht := hs.test (fun i p h => hb i p (ha i h)) hf hn
  apply ge_of_tendsto ((real_empirical_limit he f hf).const_mul (2*Q))
  filter_upwards [ht] with i hi
  have hp' : (0:ℝ) < (P i).card := by exact_mod_cast card_pos.mpr (hp i)
  have hl : (∑ _ ∈ A i, (1:ℝ)/2) ≤ ∑ z ∈ P i, f z :=
    (sum_le_sum hi).trans (sum_le_sum_of_subset_of_nonneg (ha i) (fun z _ _ => (h₁ z).1))
  rw [sum_const,nsmul_eq_mul] at hl
  change 1 ≤ 2*Q*((∑ z ∈ P i, f z)/(P i).card)
  rw [← mul_div_assoc,le_div_iff₀ hp']
  linarith only [hm i,mul_le_mul_of_nonneg_left hl hq.le]

end Directions.BandGap.Escape28
