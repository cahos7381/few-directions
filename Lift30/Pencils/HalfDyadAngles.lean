/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadTrace

/-!
# Galois symmetries of the dyadic traces
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {a d r s t z : ℂ} {k m : ℕ}

theorem sign_half (hz : z^(2*m)=1) : Sign (z^m) := by
  apply sq_eq_one_iff.mp
  rw [←pow_mul,mul_comm,hz]

theorem rooted (hz : Sign (z^m)) : z^(2*m)=1 := by
  rw [mul_comm,pow_mul];rcases hz with h|h <;> rw [h] <;> norm_num

theorem switches (hm : 0<m) (he : Even m) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : ℂ, z^(4*m)=1 → σ z=z^m*z := by
  have h₀ : (m+1).Coprime 2 := by
    rw [Nat.coprime_two_right,Nat.odd_iff]
    rw [Nat.even_iff] at he; omega
  have h₁ : (m+1).Coprime (4*m) := by
    rw [show (4:ℕ)=2*2 by decide]
    apply Nat.Coprime.mul_right (h₀.mul_right h₀)
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨σ,hσ⟩ := power_galois (by omega) h₁
  exact ⟨σ,fun z hz => (hσ z ((mem_roots (by omega)).mpr hz)).trans (pow_succ ..)⟩

theorem switched {σ : ℂ ≃+* ℂ} (hσ : ∀ x : ℂ, x^(4*m)=1 → σ x=x^m*x)
    (hz : Sign (z^m)) : σ (tr z)=z^m*tr z := by
  have h := rooted hz
  have hx : z^(4*m)=1 := by rw [show 4*m=2*m*2 by omega,pow_mul,h,one_pow]
  rw [tr_map,hσ _ hx]
  rcases hz with g|g
  · rw [g,one_mul,one_mul]
  rw [g,neg_one_mul,neg_one_mul,tr_neg]

theorem switched_square {σ : ℂ ≃+* ℂ} (hσ : ∀ x : ℂ, x^(4*m)=1 → σ x=x^m*x)
    (hz : z^(2*m)= -1) (hn : z≠0) : σ (tr z)^2=4-tr z^2 := by
  have hp : (z^2)^m= -1 := by rw [←pow_mul,hz]
  rw [←map_pow,tr_square hn,map_add,map_ofNat,switched hσ (Or.inr hp),hp]
  ring

namespace Angles
variable (h : Angles k a d r s t)
include h

theorem split_traces (he : (tr d-tr r)*(1+tr t)=(tr t-tr s)*(tr a-tr r)) :
    tr a*tr t+tr s*tr r=0 ∧ tr d*(1+tr t)=tr r-tr a*tr s := by
  obtain ⟨σ,hσ⟩ := switches (show 0<2*2^k by positivity) (even_two_mul _)
  have hs := congrArg σ he
  simp only [map_mul,map_sub,map_add,map_one,switched hσ (Or.inl h.middle),
    switched hσ (Or.inl h.high),switched hσ (Or.inl h.low),switched hσ (Or.inr h.input),
    switched hσ (Or.inr h.slope),h.middle,h.high,h.low,h.input,h.slope] at hs
  constructor
  · linear_combination (-1/2)*he + (1/2)*hs
  linear_combination (1/2)*he + (1/2)*hs

theorem parity {σ : ℂ ≃+* ℂ} (hσ : ∀ x : ℂ, x^(4*2^k)=1 → σ x=x^(2^k)*x) :
    σ (tr r)=r^(2^k)*tr r ∧ σ (tr d)= -r^(2^k)*tr d ∧ σ (tr (a^2))= -tr (a^2) := by
  have hp : (a^2)^(2^k)= -1 := by rw [←pow_mul,h.input]
  rw [switched hσ (sign_half h.high),switched hσ (sign_half h.middle),h.split,
    switched hσ (Or.inr hp),hp,neg_one_mul]
  exact ⟨rfl,rfl,rfl⟩

omit h in
theorem quarter (hk : 0<k) : Even (2^k) := even_two.pow_of_ne_zero hk.ne'

theorem equal_sq (hk : 0<k) (hs : tr a*tr t+tr s*tr r=0) :
    tr t^2=tr r^2 := by
  obtain ⟨σ,hσ⟩ := switches (show 0<2^k by positivity) (quarter hk)
  have he : tr a^2*tr t^2=tr s^2*tr r^2 := by
    rw [←mul_pow,←mul_pow,←neg_sq (tr s*tr r),eq_neg_of_add_eq_zero_left hs]
  have hg := congrArg σ he
  have hu {x : ℂ} (hx : x^(2*2^k)=1) : σ (tr x)^2=tr x^2 := by
    rw [switched hσ (sign_half hx),mul_pow,←pow_mul,mul_comm (2^k),hx,one_mul]
  simp only [map_mul,map_pow,switched_square hσ h.input h.ax,switched_square hσ h.slope h.sy,
    hu h.low,hu h.high] at hg
  linear_combination (1/4)*he + (1/4)*hg

end Angles


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
