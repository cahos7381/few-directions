/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

open Real Fibres GrowthTypes
variable {d k : ℕ} {b : Bool} {T : Finset Point}

theorem sublinear {C : ℕ} (hd : 0<d)
    (hu : ∀ k : ℕ, 2≤k → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      excess A T ^ d ≤ C*k^(d-1)) : Coefficient T 0 := by
  intro mark
  rw [Nat.cast_zero,tendsto_order]
  refine ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [nonneg T mark] with k hk
    exact ha.trans_le hk
  have ht : Tendsto (fun k : ℕ => (C:ℝ)*(log k^d/(k:ℝ))) atTop (nhds 0) := by
    have hh : Tendsto (fun k : ℕ => log k^d/(k:ℝ)) atTop (nhds 0) :=
      isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using hh.const_mul (C:ℝ)
  filter_upwards [scale,ht.eventually (gt_mem_nhds (show 0<a^d by positivity))] with k hh h
  obtain ⟨hk,hl,hll,_⟩ := hh
  obtain ⟨A,h₀,h₁,hA,he⟩ := hu k hk
  have hp : 0<(k:ℝ) := by positivity
  have hn := zero_lt_one.trans_le hll
  have hh := (Nat.pow_le_pow_left (minimum_le hA h₀ h₁ T (mark k)) d).trans he
  have hu : (leastExcess T k (mark k):ℝ)^d ≤ (C:ℝ)*k^(d-1) := by exact_mod_cast hh
  rw [div_lt_iff₀ (by positivity),←mul_assoc]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (by positivity) hll)
  apply lt_of_pow_lt_pow_left₀ d (by positivity)
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right hu (pow_nonneg (log_natCast_nonneg _) d)).trans_lt ?_
  rw [←mul_div_assoc,div_lt_iff₀ hp] at h
  have hpw : (k:ℝ)^d=(k:ℝ)^(d-1)*k := by rw [←pow_succ,Nat.sub_add_cancel hd]
  rw [hpw]
  linarith only [mul_lt_mul_of_pos_right h (show 0<(k:ℝ)^(d-1) by positivity)]

theorem nonactive (he : ∀ z∈T, z.2≠0) (ht : ¬Admissible T) : Coefficient T 0 := by
  rcases Rank.trichotomy he with ⟨h,_⟩|⟨_,h,_⟩|⟨_,_,d,h,_⟩
  · contradiction
  · obtain ⟨C,hu⟩ := h.bounded
    apply sublinear (C:=C) (by decide : 0<1)
    simpa only [pow_one,Nat.sub_self,pow_zero,mul_one] using hu
  obtain ⟨C,hc⟩ := h.upper
  exact sublinear h.pos hc


end Strip

end Levels

end ComplexGap

end Directions.Critical
