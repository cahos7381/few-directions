module

public import Directions.Classification.Escape28Sparse

/-!
# The very small scale exclusion for every limit below two directions per point
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology ENNReal

namespace Directions.BandGap.Escape28

variable {P : ℕ → Finset ℂ} {μ Λ : Measure ℂ} {B c D r : ℝ} {a k p : ℕ}

theorem scale_constants (ha : 2 ≤ a) (hr : 0 < r) (D : ℝ) :
    ∃ C : ℕ, 16*Real.exp (-(C:ℝ)) ≤ 1 ∧ Real.exp (-(C:ℝ)) ≤ r ∧
      2*(a:ℝ)^2*D*Real.exp (-(C:ℝ)) ≤ 1 ∧ (Real.exp (-(C:ℝ)))^2 ≤ (a:ℝ)⁻¹ := by
  have hz : Tendsto (fun C : ℕ => Real.exp (-(C:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₁ := (hz.const_mul 16).eventually_lt_const (by norm_num : 16*(0:ℝ) < 1)
  have h₂ := hz.eventually_lt_const hr
  have h₃ := (hz.const_mul (2*(a:ℝ)^2*D)).eventually_lt_const (by norm_num : 2*(a:ℝ)^2*D*0 < 1)
  have h₄ := (hz.pow 2).eventually_lt_const (by simpa using (inverse_bounds ha).1 : (0:ℝ)^2 < (a:ℝ)⁻¹)
  obtain ⟨C,h₁,h₂,h₃,h₄⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  exact ⟨C,h₁.le,h₂.le,h₃.le,h₄.le⟩

theorem gap_constant (hc : c < 2) (D : ℝ) :
    ∃ a : ℕ, 2 ≤ a ∧ c < 2-(10+2*D^2)*(a:ℝ)⁻¹ := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((10+2*D^2)/(2-c))
  refine ⟨a+2,by omega,?_⟩
  have hh : (10+2*D^2)/(2-c) < ((a+2:ℕ):ℝ) := by push_cast; linarith
  have h₁ := (div_lt_iff₀ (by linarith : 0 < 2-c)).mp hh
  have h₂ : (10+2*D^2)*((a+2:ℕ):ℝ)⁻¹ < 2-c := by
    rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  linarith

theorem Limit.fixed (h : Limit P μ Λ B c) (hc : c < 2) :
    ∃ (D : ℝ) (a : ℕ), 0 < D ∧ 2 ≤ a ∧ ∀ N : ℕ, 0 < N →
      ∃ C : ℕ, 16*Real.exp (-(C:ℝ)) ≤ 1 ∧ ∀ᶠ i in atTop,
        Slack (P i) D a (Real.exp (-(C:ℝ))) ∧
        Sparse (P i) (Real.exp (-(C:ℝ))) ((P i).card/N) := by
  let D := 2*|B|+1
  obtain ⟨a,ha,hgap⟩ := gap_constant hc D
  refine ⟨D,a,by unfold D; positivity,ha,?_⟩
  intro N hN
  obtain ⟨r,hr,hs⟩ := h.sparse hN
  obtain ⟨C,hC,hr',hw,hq⟩ := scale_constants ha hr D
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,h.ratio.eventually_lt_const (h.mass.trans_lt hgap)] with i hi hh
  have hp := card_pos.mpr (h.nonempty i)
  have hp' : (0:ℝ) < (P i).card := by exact_mod_cast hp
  refine ⟨⟨(h.regular i).gen,hp,h.isotropic i,ha,?_,hw,hq,
    ((div_lt_iff₀ hp').mp hh).le⟩,hi.mono hr'⟩
  intro p hp y hy
  unfold D
  linarith [norm_sub_le_of_le (h.bounded i p hp) (h.bounded i y hy),le_abs_self B]

theorem Limit.close (h : Limit P μ Λ B c) (hc : c < 2) (hk : 0 < k) (hp : 0 < p) :
    ∀ᶠ i in atTop, ∀ x : ℝ, 0 ≤ x → ((P i).card:ℝ) ≤ x^p →
      k*(closeSet (P i) (Real.exp (-x))).card ≤ (P i).card := by
  obtain ⟨D,a,hD,ha,hf⟩ := h.fixed hc
  have ha' : 0 < a := by omega
  have h₀ : 0 < cost a k := by unfold cost; positivity
  have h₁ : 0 < firstWeight a k := ha'.trans_le (nextWeight_le h₀ a)
  have h₂ : 0 < stripCost a k := by unfold stripCost; positivity
  obtain ⟨C,hC,he⟩ := hf (stripCost a k) h₂
  filter_upwards [he,h.size.eventually (eventually_ge_atTop (closeLimit a k p C))]
    with i hi hn
  exact fun _ hx hx' => close_bound hi.1 (h.regular i) (h.nochief i) hD hC hk hp hi.2
    (Nat.mul_div_le _ _) hn hx hx'

end Directions.BandGap.Escape28
