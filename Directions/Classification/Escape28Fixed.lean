module

public import Directions.Classification.Escape28Rates

/-!
# Excluding every fixed large occupancy scale by linear growth of the limit
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c r ρ : ℝ} {Q : ℕ}

theorem Limit.no_fixed (h : Limit P μ Λ B c) (hQ : 0 < Q)
    (hm : ∀ z : ℂ, 2*(Q:ℝ)*μ.real (Metric.closedBall z r) < 1) :
    ∀ᶠ i in atTop, loaded (P i) r Q = ∅ := by
  have := h.probability
  by_contra hh
  obtain ⟨φ,hφ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  choose x hx using fun i => Finset.ne_empty_iff_nonempty.mp (hfail i)
  have hb (i : ℕ) : x i ∈ Metric.closedBall (0:ℂ) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h.bounded _ _ (mem_filter.mp (hx i)).1
  obtain ⟨p,_,ψ,hψ,hz⟩ := (isCompact_closedBall (0:ℂ) B).tendsto_subseq hb
  let S := fun i => P (φ (ψ i))
  let A := fun i => node (S i) r (x (ψ i))
  have ha : Captured A (Metric.closedBall p r) := by
    intro σ hσ y hy z hy'
    have ht := (hz.comp hσ.tendsto_atTop).dist hy'
    exact Metric.mem_closedBall.mpr (by
      rw [dist_comm]
      exact le_of_tendsto ht (Eventually.of_forall fun i => (mem_node.mp (hy i)).2))
  have hs : ∀ i, ((S i).card:ℝ) ≤ (Q:ℝ)*(A i).card := by
    intro i
    exact_mod_cast (show (S i).card ≤ Q*(A i).card from (mem_filter.mp (hx (ψ i))).2)
  have hl : EmpiricalLimit S μ := fun f hf =>
    ((h.limit f hf).comp hφ.tendsto_atTop).comp hψ.tendsto_atTop
  exact (hm p).not_ge (captured_mass (fun i => h.nonempty (φ (ψ i))) hl
    (fun i => h.bounded (φ (ψ i))) Metric.isClosed_closedBall
    (fun _ => filter_subset _ _) ha (by positivity) hs)

theorem Limit.fixed_piles (h : Limit P μ Λ B c) (hp : 0 < ρ) (hu : ρ ≤ 1/4) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ᶠ i in atTop, pile (P i) ρ j = ∅ := by
  have := h.probability
  obtain ⟨M,hM,hg⟩ := h.linear
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*M)
  refine ⟨J,?_⟩
  intro j hj
  let k := 2^j
  have he : 2*M < (2:ℝ)^k := by
    have hh : J ≤ 2^k := hj.trans ((Nat.lt_two_pow_self (n := j)).le.trans
      (Nat.lt_two_pow_self (n := k)).le)
    exact hJ.trans_le (by exact_mod_cast hh)
  have hv (z : ℂ) : 2*((2^k:ℕ):ℝ)*μ.real (Metric.closedBall z (mesh ρ j)) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hg z _ (pow_pos hp _)) (by positivity)) ?_
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change 2*(2:ℝ)^k*(M*ρ^k) < 1
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2*ρ)
      (by linarith : 2*ρ ≤ (2:ℝ)⁻¹) k
    rw [mul_pow,inv_pow] at hh
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*M)
    have h₁ : 2*M*((2:ℝ)^k)⁻¹ < 1 := by rw [← div_eq_mul_inv,div_lt_one (by positivity)]; exact he
    exact lt_of_eq_of_lt (by ring) (hm.trans_lt h₁)
  filter_upwards [h.no_fixed (by positivity : 0 < 2^k) hv] with i hi
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hw⟩ := mem_filter.mp hx
  have hh : 2^rate (P i).card j ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have hm : x ∈ loaded (P i) (mesh ρ j) (2^k) :=
    mem_filter.mpr ⟨hx,hw.trans (Nat.mul_le_mul_right _ hh)⟩
  rw [hi] at hm
  exact notMem_empty _ hm

end Directions.BandGap.Escape28
