/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.SecondLower.CGSharpPotential

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Sharp

/-! A single inequality per occupied class. Large classes earn their
logarithmic deficit through concavity. Small classes use a constant
reserve paid once per class. -/

open Real

variable {m u a W D C : ℝ} {Z : Finset ℂ} {h : ℂ → ℝ}

theorem optimize (hm : 0<m) (hu : 0<u) :
    m*(1+log u) ≤ m*log m+u := by
  have hh := log_le_sub_one_of_pos (show 0<u/m by positivity)
  rw [log_div hu.ne' hm.ne'] at hh
  field_simp at hh
  linarith only [hh]

theorem large_class {S : ℝ} (hm : 1≤m) (hu : 0≤u) (hD : 0<D)
    (hC : D+1≤C) (h : u+log m ≤ a) (ha : a+1≤W)
    (hS : S≤m*phi W a-m*D*(log W-log (u+D+1))) :
    m*u+S/D+m*C+m*(1+log W) ≤ (m+1)*potential W D C a := by
  have hm' := zero_lt_one.trans_le hm
  have hl := log_nonneg hm
  have hp := phi_nonneg (show 0≤a by linarith) ha
  have ht : S/D ≤ m*phi W a/D-m*(log W-log (u+D+1)) := by
    field_simp
    linarith only [hS]
  have hv : 0≤phi W a/D := div_nonneg hp hD.le
  have ho := optimize hm' (show 0<u+D+1 by positivity)
  unfold potential
  simp only [div_eq_mul_inv] at ht hv ⊢
  linarith only [hC,hl,h,hv,ht,ho,mul_le_mul_of_nonneg_left h hm'.le]

theorem small_class {S : ℝ} (hm : 1≤m) (hu : 0≤u) (hD : 0<D)
    (hC : exp D*(1+log W)≤C) (h : u+log m ≤ a) (ha : a+1≤W)
    (hl : log m<D) (hS : S≤m*phi W a) :
    m*u+S/D+m*C+m*(1+log W) ≤ (m+1)*potential W D C a := by
  have hm' := zero_lt_one.trans_le hm
  have hv := log_nonneg hm
  have h₀ : 0≤a := by linarith
  have hp := phi_nonneg h₀ ha
  have ht := div_le_div_of_nonneg_right hS hD.le
  have hx := div_nonneg hp hD.le
  have hb := log_nonneg (show 1≤W by linarith)
  have hh := (mul_le_mul_of_nonneg_right ((log_le_iff_le_exp hm').mp hl.le)
    (show 0≤1+log W by linarith)).trans hC
  have hu' : u≤a := by linarith
  unfold potential
  simp only [div_eq_mul_inv] at ht hx ⊢
  linarith only [ht,hx,h₀,hh,mul_le_mul_of_nonneg_left hu' hm'.le]

theorem local_class (hz : Z.Nonempty) (hh : ∀ x∈Z, 0≤h x) (hD : 0<D)
    (hC : D+1≤C) (hC' : exp D*(1+log W)≤C) (ha : a+1≤W)
    (he : (∑ x∈Z,h x)+(Z.card:ℝ)*log Z.card ≤ (Z.card:ℝ)*a) :
    ∑ x∈Z, (potential W D C (h x)+(1+log W)) ≤
      ((Z.card:ℝ)+1)*potential W D C a := by
  let m := (Z.card:ℝ)
  let u := (∑ x∈Z,h x)/m
  have hm : 1≤m := by unfold m;exact_mod_cast card_pos.mpr hz
  have hm' := zero_lt_one.trans_le hm
  have hu : 0≤u := div_nonneg (sum_nonneg hh) hm'.le
  have hs : (∑ x∈Z,h x)=m*u := by unfold u;rw [mul_div_cancel₀ _ hm'.ne']
  have ha' : u+log m≤a := by
    apply le_of_mul_le_mul_left _ hm'
    change (∑ x∈Z,h x)+m*log m ≤ m*a at he
    rw [mul_add,←hs]
    exact he
  let S := ∑ x∈Z, phi W (h x)
  have hsum : (∑ x∈Z, (potential W D C (h x)+(1+log W))) =
      m*u+S/D+m*C+m*(1+log W) := by
    unfold potential S m
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div]
    rw [hs,mul_add _ 1]
  rw [hsum]
  rcases le_or_gt D (log m) with hl|hl
  · have ht := tangent_sum hh (show 0≤u+D by positivity)
      (show u+D≤a by linarith) ha
    rw [hs] at ht
    change S≤m*phi W a+(m*u-m*(u+D))*(log W-log (u+D+1)) at ht
    exact large_class hm hu hD hC ha' ha (by linarith only [ht])
  have ht := tangent_sum hh hu (show u≤a by linarith [log_nonneg hm]) ha
  rw [hs] at ht
  change S≤m*phi W a+(m*u-m*u)*(log W-log (u+1)) at ht
  exact small_class hm hu hD hC' ha' ha hl (by linarith only [ht])

end Directions.Critical.ComplexGap.Sharp
