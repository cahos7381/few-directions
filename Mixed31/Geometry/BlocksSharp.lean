/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksLow

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

theorem Low.constant (hlow : Low d H J C ρ c Y α Z)
    (hd : 0 < d) (ha : 0 < α) (hap : α < ρ)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hH : 0 < H) : c ≤ Z := by
  obtain ⟨β, hb, hp⟩ := exists_between hap
  have htlim (t : ℝ) (ht : 0 < t) :
      c*(((d:ℝ)+1)*(1-C/(ρ-β)*t*Z)-1) ≤ (d:ℝ)*Z := by
    have hh := (tendsto_const_nhds (x := (d:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
    have hh' := (hh.add_const Z).const_mul (d:ℝ)
    rw [zero_add] at hh'
    apply ge_of_tendsto hh'
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact hlow.bound hd ha hb hp hC hc hH ht hM
  have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C/(ρ-β))
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).sub (h₁.mul_const Z)).const_mul ((d:ℝ)+1)
  have h₃ := (h₂.sub_const 1).const_mul c
  simp only [mul_zero, zero_mul, sub_zero, mul_one, add_sub_cancel_right] at h₃
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  rw [mul_comm Z]
  exact le_of_tendsto h₃ (Eventually.of_forall fun n => htlim _ (by positivity))

theorem sharp (hd : 0 < d) (hH : 0 < H) (hc : 0 < c)
    (hC : 0 ≤ C) (hp : 0 < ρ) (ha : a < ρ*c^d) :
    ∀ᶠ k : ℕ in atTop, ∀ e : ℕ, Estimate d H J k e C ρ c Y →
      a < ((e:ℝ)/k)^d*log k := by
  have hf := (div_lt_iff₀ (pow_pos hc d)).mpr (max_lt (by positivity) ha)
  obtain ⟨α, hα, hαρ⟩ := exists_between hf
  have ha₀ : 0 < α := lt_of_le_of_lt (by positivity) hα
  let Z := (max 0 a/α)^((d:ℝ)⁻¹)
  have hB : 0 ≤ Z := rpow_nonneg (by positivity) _
  have hB' : Z^d = max 0 a/α := rpow_inv_natCast_pow (by positivity) hd.ne'
  by_contra h
  have hl : Low d H J C ρ c Y α Z := by
    unfold Low
    apply ((not_eventually.mp h).and_eventually (eventually_gt_atTop 1)).mono
    rintro k ⟨hh, hk⟩
    push Not at hh
    obtain ⟨e, he, hm⟩ := hh
    refine ⟨e, he, ?_⟩
    have hx := scale_pos d ha₀ hk
    apply (pow_le_pow_iff_left₀ (by positivity) hB hd.ne').mp
    rw [mul_pow, hB', scale_pow hd ha₀ hk, mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm.trans (le_max_right _ _)) ha₀.le
  have hh := pow_le_pow_left₀ hc.le (hl.constant hd ha₀ hαρ hC hc.le hH) d
  rw [hB'] at hh
  have h₀ := (le_div_iff₀ ha₀).mp hh
  rw [mul_comm] at h₀
  exact ((div_lt_iff₀ (pow_pos hc d)).mp hα).not_ge h₀


end Blocks

end Label

end ComplexGap

end Directions.Critical
