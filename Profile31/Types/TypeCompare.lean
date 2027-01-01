/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypeLaw

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! Distinct powers and the iterated-logarithmic correction yield
mutually exclusive orders of growth. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

variable {r s : ℕ} {b t : Bool}

theorem one_W (k : ℕ) : 1≤W k :=
  le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem one_factor (b : Bool) (k : ℕ) : 1≤factor b k := by
  cases b
  · exact le_rfl
  exact le_add_of_nonneg_right (log_nonneg (one_W _))

theorem large_W : Tendsto W atTop atTop :=
  tendsto_atTop_add_const_left _ 1
    (tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop))

theorem compare (hr : Law T r b) (hs : Law T s t) :
    ∃ D : ℝ, 0<D ∧ ∀ k : ℕ, 2≤k →
      factor b k ^ s * W k ^ r ≤ D * factor t k ^ r * W k ^ s := by
  obtain ⟨c,hc,hl⟩ := hr.lower
  obtain ⟨C,hC,hu⟩ := hs.upper
  refine ⟨C^r/c^s,by positivity,fun k hk => ?_⟩
  obtain ⟨A,_,_,ha,h⟩ := hu k hk
  have hh := hl A (ha.symm ▸ hk)
  rw [ha] at hh
  have hw := zero_lt_one.trans_le (one_W k)
  have hb := zero_lt_one.trans_le (one_factor b k)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh s)
    (show 0≤W k^r by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r)
    (show 0≤W k^s by positivity)
  simp only [mul_pow,←pow_mul] at h₁ h₂
  rw [Nat.mul_comm s r] at h₂
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)^(r*s) by positivity)
  linarith only [h₁,h₂]

theorem scale_small (r : ℕ) (D : ℝ) (hd : 0<D) (b : Bool) :
    ∀ᶠ k : ℕ in atTop, D*factor b k^r < W k := by
  have ht : Tendsto (fun k : ℕ => log (W k)^r/W k) atTop (nhds 0) :=
    isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp large_W
  filter_upwards [ht.eventually (gt_mem_nhds (show 0<1/(D*2^r) by positivity)),
    (tendsto_log_atTop.comp large_W).eventually (eventually_ge_atTop 1)] with k hk hl
  have hw := zero_lt_one.trans_le (one_W k)
  change 1≤log (W k) at hl
  have hb : factor b k ≤ 2*log (W k) := by cases b <;> simp [factor] <;> linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (one_factor b k)) hb r) hd.le)
  rw [div_lt_div_iff₀ hw (by positivity)] at hk
  rw [mul_pow]
  linarith only [hk]

end GrowthTypes

end ComplexGap

end Directions.Critical
