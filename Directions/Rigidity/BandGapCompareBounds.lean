module

public import Directions.Rigidity.BandGapCompareDouble

/-!
# Positive finite two-sided bounds at every fixed positive scale
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open MeasureTheory Filter
open scoped Topology ENNReal

variable {γ : Measure ℝ} {v w r s t u β c : ℝ}

variable {x y z a b : ℝ} {m g : ℝ → ℝ}

variable {l h d e : ℝ} {A B : Bool → ℝ → ℝ}


theorem bounded_scale_pow (ht : 0 < t) (hb : BoundedScale m t) (n : ℕ) :
    BoundedScale m (t^n) := by
  obtain ⟨K,hK,h⟩ := hb
  refine ⟨K^n,by positivity,?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
      filter_upwards [ih,(radius_change (pow_pos ht n)).eventually h] with r hr hh
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left hr hK.le)

theorem bounded_scale_of_double (hm : Monotone m) (hd : DoublingWindow m) (s : ℝ) :
    BoundedScale m s := by
  obtain ⟨t,ht,h⟩ := hd
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt s ht
  obtain ⟨K,hK,hb⟩ := bounded_scale_pow (by linarith : 0 < t) h n
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with r hr hp
  exact (hm (mul_le_mul_of_nonneg_right hn.le (show 0 < r from hp).le)).trans hr

theorem mass_ratio_bounded (hp : PositiveNear m) (hm : Monotone m) (hd : DoublingWindow m)
    (s : ℝ) : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (massRatio m s) := by
  obtain ⟨K,_,hb⟩ := bounded_scale_of_double hm hd s
  apply isBoundedUnder_of_eventually_le (a:=K)
  filter_upwards [hp,hb] with r hr hh
  exact (div_le_iff₀ hr).mpr hh

theorem mass_ratio_lower (hp : PositiveNear m) (hm : Monotone m) (hd : DoublingWindow m)
    (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), K ≤ massRatio m s r := by
  obtain ⟨K,hK,hb⟩ := bounded_scale_of_double hm hd s⁻¹
  refine ⟨K⁻¹,inv_pos.mpr hK,?_⟩
  filter_upwards [hp,(radius_change hs).eventually hb] with r hr hh
  rw [inv_mul_cancel_left₀ hs.ne'] at hh
  exact (le_div_iff₀ hr).mpr ((inv_mul_le_iff₀ hK).mpr hh)

end BandGap

end Directions
