module

public import Addenda.Asymptotics.Power28TwoPass

/-!
# Polynomial exclusion of near neighbors outside the principal conic regime
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c ρ : ℝ} {A J n : ℕ}

theorem log_size (h : Limit P μ Λ B c) :
    Tendsto (fun i => Nat.log 2 (P i).card) atTop atTop := by
  apply tendsto_atTop.mpr
  intro d
  filter_upwards [h.size.eventually (eventually_ge_atTop (2^d))] with i hi
  exact Nat.le_log_of_pow_le (by decide) hi

def nextDepth (a D : ℕ) := max D (loadCost (newCost a D) 0)

def fullDepth (a D : ℕ) := newCost a (nextDepth a (nextDepth a D))

theorem fullDepth_pos {a D : ℕ} (h : 0 < D) : 0 < fullDepth a D :=
  cost_pos _ ((h.trans_le (le_max_left _ _)).trans_le (le_max_left _ _))

theorem limit_at {B' q : ℝ} {a D₀ : ℕ} (h : Limit P μ Λ B c)
    (hp : 0 < ρ) (hρ : ρ < 1) (hB : 0 < B') (ha' : 0 < a)
    (hq : 16*q ≤ 1) (hD₀ : 0 < D₀) (hd : ρ^D₀ ≤ q)
    (hf : ∀ᶠ i in atTop, Slack (P i) B' a q ∧ Sparse (P i) q ((P i).card/(8*a)))
    (htrim : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*(P i \ kept (P i) ρ 1 J).card ≤ (P i).card) :
    ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(closeSet (P i) (radius ρ (fullDepth a D₀) (P i).card)).card ≤ (P i).card := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ
  let D₁ := max D₀ (loadCost (newCost a D₀) 0)
  let D₂ := max D₁ (loadCost (newCost a D₁) 0)
  have h₁ : D₀ ≤ D₁ := le_max_left _ _
  have h₂ : D₁ ≤ D₂ := le_max_left _ _
  intro k hk
  have hcost := cost_pos' ha' hk
  obtain ⟨s,hs,hsparse⟩ := h.sparse (show 0 < (cost a k)^2 by positivity)
  let s' := min s 1
  have hs' : 0 < s' := by unfold s'; positivity
  have hz : Tendsto (fun i => ρ^(Nat.log 2 (P i).card)) atTop (𝓝 0) :=
    ht.comp (log_size h)
  have h₃ := ((hz.const_mul 32).mul_const (B'^3)).eventually_lt_const
    (show 32*0*B'^3 < s'^4 by rw [mul_zero,zero_mul]; positivity)
  have h₄ := (hz.mul_const B').eventually_lt_const
    (show 0*B' < s' by simpa using hs')
  filter_upwards [hf,hsparse,h₃,h₄,htrim _ hcost,h.size.eventually (eventually_ge_atTop 2),
    h.size.eventually (eventually_ge_atTop (threshold a k J))] with i hfi hsi h₃i h₄i hti hni hti'
  exact two_pass hfi.1 (h.regular i) (h.nochief i) hB hq hp hρ hd hD₀
    (le_max_right _ _) (le_max_right _ _) h₁ h₂ hni hk hti'
    (hsi.mono (min_le_left _ _)) hs' (min_le_right _ _) h₃i.le h₄i.le
    (Nat.mul_div_le ..) hfi.2 hti

theorem limit_radius (h : Limit P μ Λ B c) (hc : c < 2)
    (hp : 0 < ρ) (hρ : ρ < 1)
    (htrim : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, k*(P i \ kept (P i) ρ 1 J).card ≤ (P i).card) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(closeSet (P i) (radius ρ A (P i).card)).card ≤ (P i).card := by
  obtain ⟨B',a,hB,ha,hfix⟩ := h.fixed hc
  have ha' : 0 < a := by omega
  obtain ⟨C,hq,hf⟩ := hfix (8*a) (by positivity)
  let q := Real.exp (-(C:ℝ))
  have hq' : 0 < q := Real.exp_pos _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ
  obtain ⟨D₀,hD₀,hd⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hq')).exists
  exact ⟨fullDepth a D₀,fullDepth_pos hD₀,limit_at h hp hρ hB ha' hq hD₀ hd.le hf htrim⟩

theorem inverse_le (hn : 0 < n) {k : ℕ} (_hp : 0 < ρ)
    (hk : ((2:ℝ)⁻¹)^k ≤ ρ^A) :
    ((n:ℝ)^k)⁻¹ ≤ radius ρ A n := by
  have hw : (2:ℝ)^Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hh := pow_le_pow_left₀ (by positivity) hk (Nat.log 2 n)
  rw [← pow_mul,← pow_mul,inv_pow,mul_comm k] at hh
  rw [radius]
  exact (inv_anti₀ (by positivity)
    (show (2:ℝ)^(Nat.log 2 n*k) ≤ (n:ℝ)^k by rw [pow_mul]; gcongr)).trans hh

theorem close_mono {V : Finset ℂ} {r s : ℝ} (h : r ≤ s) : closeSet V r ⊆ closeSet V s := by
  intro x hx
  obtain ⟨hx,y,hy,hne,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,y,hy,hne,he.trans h⟩

end Directions.BandGap.Escape28.Power28

namespace Directions.BandGap.Escape28

open MeasureTheory Filter Power28
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

/-- On a fixed isotropic limit below two, there is a fixed polynomial
separation scale, independent of the target size of the exceptional set. -/
theorem Limit.power_close (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ A : ℕ, 0 < A ∧ ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(closeSet (P i) (((P i).card:ℝ)^A)⁻¹).card ≤ (P i).card := by
  obtain ⟨C,hC,J,htrim⟩ := h.trim hc (show 0 < 1 by decide)
  let ρ := Real.exp (-(C:ℝ))
  have hp : 0 < ρ := Real.exp_pos _
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < (C:ℝ) := by exact_mod_cast hC
    linarith)
  obtain ⟨A,_,hA⟩ := limit_radius h hc hp hρ htrim
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_lt_const (pow_pos hp A))).exists
  refine ⟨K,hK,?_⟩
  intro k hk'
  filter_upwards [hA k hk'] with i hi
  exact (Nat.mul_le_mul_left k (card_le_card
    (close_mono (inverse_le (card_pos.mpr (h.nonempty i)) hp hk.le)))).trans hi

end Directions.BandGap.Escape28

