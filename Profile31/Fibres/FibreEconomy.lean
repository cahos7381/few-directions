/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fibres.FibreLimit
public import Profile31.Fibres.FibreExternal
public import Profile31.Inactive.CGRank

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Fibres

/-! The normalized minimum is bounded for inactive templates,
even when their height ratios are transcendental. -/

open Real

def Affordable (T : Finset Point) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, 2≤k → ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
    (excess A T:ℝ)*(1+log (1+(k:ℝ))) ≤ C*k

theorem power_affordable {e k d C : ℕ} (hd : 0<d) (hk : 2≤k)
    (he : e^d ≤ C*k^(d-1)) :
    (e:ℝ)*(1+log (1+(k:ℝ))) ≤ ((C:ℝ)+1)*((d:ℝ)+2)*k := by
  let u := exp (log (k:ℝ)/d)
  have hp : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have h₀ := zero_lt_one.trans_le hp
  have h₁ : 0<(d:ℝ) := by positivity
  have hu : 1≤u := one_le_exp_iff.mpr (div_nonneg (log_nonneg hp) h₁.le)
  have hz : u^d=(k:ℝ) := by
    rw [show u=exp (log (k:ℝ)/d) from rfl,←exp_natCast_mul,mul_div_cancel₀ _ h₁.ne',exp_log h₀]
  have hv : (e:ℝ)*u ≤ ((C:ℝ)+1)*k := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (by linarith)) (by positivity)
      hd.ne').mp
    have hh : (e:ℝ)^d ≤ (C:ℝ)*(k:ℝ)^(d-1) := by exact_mod_cast he
    rw [mul_pow,hz,mul_pow]
    calc
      _ ≤ (C:ℝ)*(k:ℝ)^(d-1)*k := mul_le_mul_of_nonneg_right hh h₀.le
      _ = (C:ℝ)*(k:ℝ)^d := by rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hd]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num)).trans
          (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) C]) hd.ne')) (by positivity)
  have hl := log_le_log (by positivity : 0<1+(k:ℝ)) (by linarith : 1+(k:ℝ)≤2*k)
  rw [log_mul (by norm_num) h₀.ne'] at hl
  have ht : log (k:ℝ) ≤ (d:ℝ)*u := by
    rw [← div_le_iff₀' h₁]
    exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hh : 1+log (1+(k:ℝ)) ≤ ((d:ℝ)+2)*u := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ (e:ℝ)*(((d:ℝ)+2)*u) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (e:ℝ)*u*((d:ℝ)+2) := by ring
    _ ≤ ((C:ℝ)+1)*k*((d:ℝ)+2) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by ring

theorem cheap_inactive {T : Finset Point} (he : ∀ z∈T,z.2≠0) (ht : ¬Admissible T) :
    Affordable T := by
  by_cases hc : Rank.Cyclic T
  · obtain ⟨C,_,_,h,_,_⟩ := cyclic_template he hc
    refine ⟨((C:ℝ)+1)*(↑(1:ℕ)+2),by positivity,fun k hk => ?_⟩
    obtain ⟨A,h₀,h₁,ha,hu⟩ := h k hk
    exact ⟨A,h₀,h₁,ha,power_affordable (d:=1) (by decide) hk (by simpa using hu)⟩
  obtain ⟨d,C,hd,_,_,_,h⟩ := power_template he ht hc
  refine ⟨((C:ℝ)+1)*((d:ℝ)+2),by positivity,fun k hk => ?_⟩
  obtain ⟨A,h₀,h₁,ha,hu⟩ := h k hk
  exact ⟨A,h₀,h₁,ha,power_affordable hd hk hu⟩

end Fibres

end ComplexGap

end Directions.Critical
