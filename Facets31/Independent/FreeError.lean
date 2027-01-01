/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Independent.FreeLower

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Free

open Real Fibres Label IntermediateField
variable {T : Finset Point} {p z w : Point} {A : Finset ℂ}
variable {d r k : ℕ} {q : Fin d → ℂ} {v : Fin r → ℂ}

theorem perturb (d : ℕ) {x u b : ℝ} (hx : 0≤x) (hu : 0≤u)
    (hb : 1≤b) (hh : x+u≤b) : (x+u)^d ≤ x^d + d*b^d*u := by
  have hb' : 0≤b := zero_le_one.trans hb
  have hxb := (le_add_of_nonneg_right hu).trans hh
  induction d with
  | zero => simp
  | succ d ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih (add_nonneg hx hu)
    have h₂ := mul_le_mul_of_nonneg_left hh (show 0≤(d:ℝ)*b^d*u by positivity)
    have h₃ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hx hxb d).trans (le_mul_of_one_le_right (by positivity) hb)) hu
    simp only [pow_succ,Nat.cast_succ]
    linarith only [h₁,h₂,h₃]

theorem value_mono (hk : 0<log (log k)) {e e' : ℕ} (hh : e≤e') (d : ℕ) :
    value d k e ≤ value d k e' := by
  unfold value
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)) d)
    (log_natCast_nonneg _)) hk.le

theorem add_overhead (d M N : ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ e : ℕ, e≤M*k → value d k (e+N)<value d k e+ε := by
  let b := (M:ℝ)+N+1
  have hb : 1≤b := le_add_of_nonneg_left (by positivity)
  have h₀ := zero_lt_one.trans_le hb
  have ht : Tendsto (fun k : ℕ => (d:ℝ)*b^d*N*(log k/(k:ℝ))) atTop (nhds 0) := by
    have hh : Tendsto (fun k : ℕ => log k/(k:ℝ)) atTop (nhds 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using hh.const_mul ((d:ℝ)*b^d*N)
  filter_upwards [eventually_ge_atTop 1,loglog_top.eventually (eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds he)] with k hk hl hh e hu
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hp := zero_lt_one.trans_le hk'
  have hm : (e:ℝ)/k+N/k ≤ b := by
    have he₁ : (e:ℝ)/k≤M := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
    exact (add_le_add he₁ (div_le_self (by positivity) hk')).trans
      (le_add_of_nonneg_right zero_le_one)
  have hL := log_natCast_nonneg k
  have hℓ : 1≤log (log k) := hl
  rw [value,value,Nat.cast_add,add_div]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (perturb d (by positivity) (by positivity) hb hm) hL) (zero_le_one.trans hℓ)) ?_
  rw [add_mul,add_div,add_lt_add_iff_left]
  refine lt_of_le_of_lt (div_le_self (by positivity) hℓ) ?_
  apply lt_of_eq_of_lt _ hh
  ring


end Free

end Levels

end ComplexGap

end Directions.Critical
