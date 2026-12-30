module

public import Addenda.Asymptotics.Power28AngleCount

/-!
# Angular neighborhood counts are tight under actual edge sampling
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open MeasureTheory Filter
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c ρ : ℝ} {A L : ℕ}

theorem passed_sparse (htrim : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(P i \ kept (P i) ρ 1 L).card ≤ (P i).card)
    (hcut : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(closeSet (P i) (radius ρ A (P i).card)).card ≤ (P i).card)
    (k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in atTop, k*(P i \ passed (P i) ρ A L).card ≤ (P i).card := by
  filter_upwards [htrim (2*k) (by positivity),hcut (2*k) (by positivity)] with i hi he
  unfold passed
  linarith only [hi,he,Nat.mul_le_mul_left k
    (removals (P i) (kept (P i) ρ 1 L) (closeSet (P i) (radius ρ A (P i).card)))]

theorem angle_at {B' q₀ : ℝ} {a D H : ℕ} (h : Limit P μ Λ B c)
    (hp : 0 < ρ) (hρ : ρ < 1) (hA : 0 < A)
    (hB : 0 < B') (hq₀ : 16*q₀ ≤ 1) (hq₀' : 0 < q₀)
    (hD : loadCost A 0 ≤ D) (hd : ρ^D ≤ q₀) (hclose : ((2:ℝ)⁻¹)^H ≤ ρ^(104*D))
    (hf : ∀ᶠ i in atTop, Slack (P i) B' a q₀)
    (hgood : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(P i \ passed (P i) ρ A L).card ≤ (P i).card) :
    ∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ᶠ i in atTop,
      k*(busy (P i) (((P i).card:ℝ)^H)⁻¹ K).card ≤ (P i).card^2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ
  have hD' : 0 < D := lt_of_lt_of_le (by unfold loadCost; positivity) hD
  intro k hk
  obtain ⟨q',hq',hg⟩ := h.sparse (show 0 < 3*k by positivity)
  let q := min q' q₀
  have hq : 0 < q := lt_min hq' hq₀'
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_pos hp D).le
    (pow_lt_one₀ hp.le hρ hD'.ne')
  obtain ⟨l,hl⟩ := (hr.eventually_lt_const hq).exists
  have hℓ : (ρ^D)^(l+1) ≤ q :=
    (pow_le_pow_of_le_one (pow_pos hp _).le (pow_le_one₀ hp.le hρ.le) (Nat.le_succ l)).trans hl.le
  have hcost := angleCost_pos hk l
  obtain ⟨s,hs,hsparse⟩ := h.sparse (show 0 < (angleCost k l)^2 by positivity)
  let s' := min s 1
  have hs' : 0 < s' := lt_min hs zero_lt_one
  have hz : Tendsto (fun i => ρ^(Nat.log 2 (P i).card)) atTop (𝓝 0) :=
    ht.comp (log_size h)
  have h₃ := ((hz.const_mul 32).mul_const (B'^3)).eventually_lt_const
    (show 32*0*B'^3 < s'^4 by rw [mul_zero,zero_mul]; positivity)
  have h₄ := (hz.mul_const B').eventually_lt_const
    (show 0*B' < s' by simpa using hs')
  refine ⟨angleCut k l L,?_⟩
  filter_upwards [hf,hg,hsparse,h₃,h₄,hgood (3*k) (by positivity),
    h.size.eventually (eventually_ge_atTop 2),(log_size h).eventually (eventually_ge_atTop l)]
    with i hfi hgi hsi h₃i h₄i hti hni hli
  apply count_busy hti (hgi.mono (min_le_left q' q₀))
  exact count_remote hfi (h.regular i) hB hq₀ hp hρ hd hq (min_le_right _ _) hℓ hli
    hni (inverse_le (card_pos.mpr (h.nonempty i)) hp hclose) hA hD hk
    (hsi.mono (min_le_left _ _)) hs' (min_le_right _ _) h₃i.le h₄i.le (Nat.mul_div_le ..)

theorem angle_limit (h : Limit P μ Λ B c) (hc : c < 2)
    (hp : 0 < ρ) (hρ : ρ < 1) (hA : 0 < A)
    (hgood : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(P i \ passed (P i) ρ A L).card ≤ (P i).card) :
    ∃ H : ℕ, 0 < H ∧ ∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ᶠ i in atTop,
      k*(busy (P i) (((P i).card:ℝ)^H)⁻¹ K).card ≤ (P i).card^2 := by
  obtain ⟨B',a,hB,_,hfix⟩ := h.fixed hc
  obtain ⟨C,hq₀,hf⟩ := hfix 1 (by decide)
  let q₀ := Real.exp (-(C:ℝ))
  have hq₀' : 0 < q₀ := Real.exp_pos _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hρ
  obtain ⟨D,hD,hd⟩ := ((eventually_ge_atTop (loadCost A 0)).and
    (ht.eventually_lt_const hq₀')).exists
  have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  obtain ⟨H,hH,hclose⟩ := ((eventually_gt_atTop 0).and
    (ht'.eventually_lt_const (pow_pos hp (104*D)))).exists
  exact ⟨H,hH,angle_at h hp hρ hA hB hq₀ hq₀' hD hd.le hclose.le
    (hf.mono fun _ hi => hi.1) hgood⟩

end Directions.BandGap.Escape28.Power28

namespace Directions.BandGap.Escape28

open MeasureTheory Filter Power28
open scoped Topology

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c : ℝ}

/-- For a fixed limit, the number of all labels in a polynomial window about
a uniformly sampled directed edge is tight. The exponent precedes the error. -/
theorem Limit.angle_tight (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ H : ℕ, 0 < H ∧ ∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ᶠ i in atTop,
      k*(busy (P i) (((P i).card:ℝ)^H)⁻¹ K).card ≤ (P i).card^2 := by
  obtain ⟨C,hC,J,htrim⟩ := h.trim hc (show 0 < 1 by decide)
  let ρ := Real.exp (-(C:ℝ))
  have hp : 0 < ρ := Real.exp_pos _
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < (C:ℝ) := by exact_mod_cast hC
    linarith)
  obtain ⟨A,hA,hcut⟩ := limit_radius h hc hp hρ htrim
  exact angle_limit h hc hp hρ hA (passed_sparse htrim hcut)

end Directions.BandGap.Escape28

