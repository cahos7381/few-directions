/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgCut

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Exponential size caps give a logarithmic upper bound for all sizes. -/

namespace ComplexGap

namespace Algebraic

variable {b n k : ℕ} {S : Finset Chart}

theorem scale (hb : 0<b) (hk : 2≤k) :
    ∃ n : ℕ, 0<n ∧ n*b^n ≤ (2*b)*k ∧
      1+Real.log (1+(k:ℝ)) ≤ (n:ℝ)*(1+Real.log ((2*b:ℕ):ℝ)) := by
  have hex : ∃ n : ℕ, k<(2*b)^n :=
    ⟨k,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)⟩
  let n := Nat.find hex
  have hu : k<(2*b)^n := Nat.find_spec hex
  have hn : 0<n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,pow_zero] at hu
    omega
  have hl : (2*b)^(n-1) ≤ k := le_of_not_gt (Nat.find_min hex (show n-1<n by omega))
  refine ⟨n,hn,?_,?_⟩
  · calc
      _ ≤ 2^n*b^n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = (2*b)^n := (mul_pow _ _ _).symm
      _ = (2*b)*(2*b)^(n-1) := by rw [←pow_succ',Nat.sub_add_cancel hn]
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  have hu' : (1:ℝ)+k ≤ ((2*b:ℕ):ℝ)^n := by
    exact_mod_cast (show 1+k≤(2*b)^n by omega)
  have hlog := Real.log_le_log (by positivity) hu'
  rw [Real.log_pow] at hlog
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  rw [mul_add,mul_one]
  exact add_le_add hn' hlog

theorem Envelope.scaled_blocks (E : Envelope S) (hr : ∀ z∈S,z.1≠0) (hk : 2≤k) :
    ∃ (n : ℕ) (H : Block S n), 0<n ∧ n*H.size ≤ (2*E.base)*k ∧
      1+Real.log (1+(k:ℝ)) ≤ (n:ℝ)*(1+Real.log ((2*E.base:ℕ):ℝ)) := by
  obtain ⟨n,hn,hb,hl⟩ := scale E.base_pos hk
  obtain ⟨H,hH⟩ := E.blocks hr hn
  exact ⟨n,H,hn,(Nat.mul_le_mul_left n hH).trans hb,hl⟩

theorem promote {M e C : ℕ} (hM : 0<M) (he : n*e ≤ C*k)
    (hl : 1+Real.log (1+(k:ℝ)) ≤ (n:ℝ)*(1+Real.log (M:ℝ))) :
    (e:ℝ)*(1+Real.log (1+(k:ℝ))) ≤ ((C:ℝ)*(1+Real.log (M:ℝ)))*k := by
  have hp : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hu : (n:ℝ)*e ≤ C*(k:ℝ) := by exact_mod_cast he
  calc
    _ ≤ (e:ℝ)*(n*(1+Real.log (M:ℝ))) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((n:ℝ)*e)*(1+Real.log (M:ℝ)) := by ring
    _ ≤ (C*(k:ℝ))*(1+Real.log (M:ℝ)) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

end Algebraic

end ComplexGap

end Directions.Critical
