module

public import Lift30.Background.Structure.PolarOld

/-!
# The eighth-root obstruction to two opposite endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {p x y z v t : ℂ} {h : ℕ}

/-- An exponent congruent to five modulo eight, invertible modulo h. -/
theorem fifth (hh : 0 < h) : ∃ m : ℕ, Odd m ∧ (1+4*m).Coprime h := by
  obtain ⟨k,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  refine ⟨m,ho,Nat.Coprime.mul_right ?_ ?_⟩
  · exact Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (by rw [Nat.odd_iff];omega))
  rw [mul_comm 4,Nat.coprime_add_mul_left_left]
  simp

theorem not_eighth (hv : v^2 = -1) (ht : t^2 = v)
    (ha : ‖1+v+t‖ ≤ 2) (hb : ‖1+v-t‖ ≤ 2) : False := by
  have ht' : t^4 = -1 := by rw [show 4=2*2 by decide,pow_mul,ht,hv]
  have hu : ‖t‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 4 ≠ 0)).mp
    rw [←norm_pow,ht',norm_neg,norm_one,one_pow]
  have hc := unit_conj hu
  have h₁ : (t + conj t + 1)*t = 1+v+t := by
    linear_combination hc + ht
  have h₂ : (-t - conj t + 1)*t = -(1+v-t) := by
    linear_combination -hc - ht
  rw [←h₁,norm_mul,hu,mul_one] at ha
  rw [←norm_neg,←h₂,norm_mul,hu,mul_one] at hb
  have h₁ := (re_le_norm _).trans ha
  have h₂ := (re_le_norm _).trans hb
  simp only [add_re,sub_re,neg_re,one_re,conj_re] at h₁ h₂
  have h₃ : (2*t.re)^2 = 2 := by
    apply ofReal_injective
    rw [ofReal_pow,←add_conj,ofReal_ofNat]
    apply mul_left_cancel₀ (pow_ne_zero 2 (unit_ne hu))
    linear_combination ht' + (2*t^2+t*conj t+1)*hc
  nlinarith [mul_nonneg (show 0 ≤ 1-2*t.re by linarith) (show 0 ≤ 1+2*t.re by linarith)]

theorem chain_formula (he : pencil x y 1 1 (-x) z = 0) :
    (1-x^2)*(z-y) = 2*x*(1-y)*(1-z) := by
  unfold pencil at he
  linear_combination -he

theorem chain_norm (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hx : x ≠ 0) (hv : y = v*z)
    (ht : 2*x*t = (1-x^2)*(1-v)) (he : pencil x y 1 1 (-x) z = 0) :
    ‖1+v+t‖ ≤ 2 := by
  have h : 1+v+t = y+z⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hx) (unit_ne hz))
    rw [mul_add _ y,mul_inv_cancel_right₀ (unit_ne hz)]
    linear_combination z*ht + chain_formula he + (1-x^2-2*x)*hv
  rw [h]
  exact (norm_add_le ..).trans (by rw [hy,norm_inv,hz];norm_num)

theorem no_eighth (hh : 0 < h) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hz : z ∈ roots h) (ht : Touch p 1) (hf : Through p x y) (hg : Through p (-x) z)
    (ha : x^4 = -1) (hv : v^2 = -1) (he : y = v*z) : False := by
  obtain ⟨m,ho,hm⟩ := fifth hh
  have hu := unit_ne (roots_unit hh hx)
  let t := (1-x^2)*(1-v)/(2*x)
  have hq : 2*x*t = (1-x^2)*(1-v) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)
  have hq' : t^2 = v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hu))
    rw [←mul_pow,hq,mul_pow,show (1-x^2)^2 = -2*x^2 by linear_combination ha,
      show (1-v)^2 = -2*v by linear_combination hv]
    ring
  have hone : (1 : ℂ) ∈ roots h := (mem_roots hh).mpr (one_pow _)
  have hn : -x ∈ roots h := by
    rw [←one_mul x,←neg_mul,←ha]
    exact mul_mem_roots hh (by rw [mem_roots hh,←pow_mul,mul_comm,pow_mul,
      (mem_roots hh).mp hx,one_pow]) hx
  have h₁ := conjugated hh (Nat.coprime_one_left h) hx hy hone hone hn hz hf ht hg
  simp only [pow_one] at h₁
  have h₂ := conjugated hh hm hx hy hone hone hn hz hf ht hg
  have hx' : x^(1+4*m) = -x := by rw [pow_add,pow_one,pow_mul,ha,ho.neg_one_pow,mul_neg_one]
  have hv' : v^(1+4*m) = v := by
    rw [pow_add,pow_one,pow_mul,show (4 : ℕ) = 2*2 by decide,pow_mul,hv]
    simp
  have he' : y^(1+4*m) = v*z^(1+4*m) := by rw [he,mul_pow,hv']
  rw [show (-x)^(1+4*m) = -(x^(1+4*m)) by
        exact Odd.neg_pow (by rw [Nat.odd_iff];omega) _,hx',one_pow] at h₂
  apply not_eighth hv hq' (chain_norm (roots_unit hh hy) (roots_unit hh hz) hu he hq h₁)
  rw [sub_eq_add_neg]
  exact chain_norm (by rw [norm_pow,roots_unit hh hy,one_pow])
    (by rw [norm_pow,roots_unit hh hz,one_pow]) (neg_ne_zero.mpr hu) he'
    (by rw [neg_sq,mul_neg,mul_neg,neg_mul,neg_neg,hq]) h₂

end Polar

end Directions
