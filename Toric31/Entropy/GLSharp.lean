/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Entropy.GLBad

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label.General

open Fibres Real
open scoped Pointwise Topology
variable {d r C L k e m M H N : ℕ}
variable {q : Fin d → ℂ} {v : Fin r → ℂ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X ℓ : ℝ}

variable {J : ℕ} {Y Z : ℝ}
/-- For each fixed admissible pair of heights, first let the number of
blocks increase, then let the block scale decrease to zero. -/
theorem Low.constant (hlow : Low d r C L H J c Y Z) (hd : 0 < d) (hr : 0 < r)
    (ha : 0 < a) (ha' : a < (d:ℝ)⁻¹)
    (hc : 0 ≤ c) (hH : 0 < H)
    (hD : 0 < D) (hD' : (r:ℝ)*a*D^d = 1) :
    c ≤ D*Z := by
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  obtain ⟨p, hbp, hp⟩ := exists_between hb
  have htlim (t : ℝ) (ht : 0 < t) :
      c*(((d:ℝ)+1)*(1-p*d*L/(p-b)*t*Z)-1) ≤ D*d*Z := by
    have hh := (tendsto_const_nhds (x := (d:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
    have hh' := (hh.add_const Z).const_mul (D*d)
    rw [zero_add] at hh'
    apply ge_of_tendsto hh'
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact hlow.bound hd hr ha hab hbp hp hc hH hD hD' ht hM
  have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p*d*L/(p-b))
  have h₂ := ((tendsto_const_nhds (x := (1:ℝ))).sub (h₁.mul_const Z)).const_mul ((d:ℝ)+1)
  have h₃ := (h₂.sub_const 1).const_mul c
  simp only [mul_zero, zero_mul, sub_zero, mul_one, add_sub_cancel_right] at h₃
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
  rw [mul_right_comm D]
  exact le_of_tendsto h₃ (Eventually.of_forall fun n => htlim _ (by positivity))

theorem Low.lower (hlow : Low d r C L H J c Y Z) (hd : 0 < d) (hr : 0 < r) (hH : 0 < H) (hc : 0 < c) (hB : 0 ≤ Z) :
    (r:ℝ)*c^d/d ≤ Z^d := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  by_contra! hsmall
  have hcrit : Z^d / (c^d*r) < (d:ℝ)⁻¹ := by
    apply (div_lt_iff₀ (by positivity)).mpr
    refine hsmall.trans_eq ?_
    field_simp
  obtain ⟨a, ha, ha'⟩ := exists_between hcrit
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  let D := (1/((r:ℝ)*a))^((d:ℝ)⁻¹)
  have hD : 0 < D := by unfold D; positivity
  have hD' : (r:ℝ)*a*D^d = 1 := by
    unfold D
    rw [rpow_inv_natCast_pow (by positivity) hd.ne']
    field_simp
  have hcap := pow_le_pow_left₀ hc.le (hlow.constant hd hr ha₀ ha' hc.le hH hD hD') d
  rw [mul_pow] at hcap
  have hfinal := mul_le_mul_of_nonneg_left hcap (mul_pos hr' ha₀).le
  have he : (r:ℝ)*a*(D^d * Z^d) = Z^d := by rw [← mul_assoc, hD', one_mul]
  have hcontra := (div_lt_iff₀ (by positivity)).mp ha
  linarith only [hfinal, he, hcontra]

/-- The sharp liminf from the common-threshold estimate, uniformly over all
admissible integer losses at each sufficiently large cardinality. -/
theorem sharp (hd : 0 < d) (hr : 0 < r) (hH : 0 < H) (hc : 0 < c)
    (ha : a < (r:ℝ)*c^d/d) :
    ∀ᶠ k : ℕ in atTop, ∀ e : ℕ, Estimate d r C L H J k e c Y →
      a < ((e:ℝ)/k)^d*log k / log (log k) := by
  let Z := (max 0 a)^((d:ℝ)⁻¹)
  have hB : 0 ≤ Z := rpow_nonneg (le_max_left _ _) _
  have hB' : Z^d = max 0 a := rpow_inv_natCast_pow (le_max_left _ _) hd.ne'
  by_contra h
  have hl : Low d r C L H J c Y Z := by
    unfold Low
    apply (((not_eventually.mp h).and_eventually (level_top.eventually_gt_atTop 0)).and_eventually
      (eventually_gt_atTop 1)).mono
    rintro k ⟨⟨hh, hℓ⟩, hk⟩
    push Not at hh
    obtain ⟨e, he, hm⟩ := hh
    refine ⟨e, he, ?_⟩
    have hx := scale_pos d hℓ
    apply (pow_le_pow_iff_left₀ (by positivity) hB hd.ne').mp
    rw [mul_pow, hB']
    have hs : (scale d k)^d = log k / level k :=
      (eq_div_iff hℓ.ne').mpr (scale_product hd hk hℓ)
    rw [hs, mul_comm, ← mul_div_assoc]
    exact hm.trans (le_max_right _ _)
  have hh := hl.lower hd hr hH hc hB
  rw [hB'] at hh
  exact (max_lt (by positivity) ha).not_ge hh


end Label.General

end ComplexGap


end Directions.Critical
