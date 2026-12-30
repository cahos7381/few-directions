module

public import Lift30.Background.Structure.PolarOffset

/-!
# A divisibility test at a tangent with prescribed offset
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord

variable {a b s : ℂ} {h : ℕ}

/-- Clearing an odd denominator, the fourth power is twice an algebraic integer. -/
def Small (a : ℂ) : Prop := ∃ m : ℕ, Odd m ∧ ∃ u : ℂ, IsIntegral ℤ u ∧ (m*a)^4 = 2*u

theorem small_int {u : ℂ} (hu : IsIntegral ℤ u) (he : a^4 = 2*u) : IsIntegral ℤ a :=
  IsIntegral.of_pow (by decide : 0 < 4) (by rw [he];exact two_int.mul hu)

theorem small_sub {u v : ℂ} (hu : IsIntegral ℤ u) (hv : IsIntegral ℤ v)
    (h₁ : a^4 = 2*u) (h₂ : b^4 = 2*v) :
    ∃ w : ℂ, IsIntegral ℤ w ∧ (a-b)^4 = 2*w := by
  have ha := small_int hu h₁
  have hb := small_int hv h₂
  refine ⟨_,(((hu.add hv).sub ((two_int.mul (ha.pow 3)).mul hb)).sub
    ((two_int.mul ha).mul (hb.pow 3))).add
      (((two_int.add isIntegral_one).mul (ha.pow 2)).mul (hb.pow 2)),?_⟩
  linear_combination h₁+h₂

theorem small_mul {u : ℂ} (hu : IsIntegral ℤ u) (he : a^4 = 2*u) (m : ℕ) :
    ∃ w : ℂ, IsIntegral ℤ w ∧ (m*a)^4 = 2*w := by
  have hm : IsIntegral ℤ (m : ℂ) := isIntegral_natCast _
  exact ⟨_,(hm.pow 4).mul hu,by rw [mul_pow,he];ring⟩

theorem Small.sub (ha : Small a) (hb : Small b) : Small (a-b) := by
  obtain ⟨m,hm,u,hu,h₁⟩ := ha
  obtain ⟨n,hn,v,hv,h₂⟩ := hb
  obtain ⟨i,hi,h₃⟩ := small_mul hu h₁ n
  obtain ⟨j,hj,h₄⟩ := small_mul hv h₂ m
  obtain ⟨k,hk,h₅⟩ := small_sub hi hj h₃ h₄
  refine ⟨m*n,hm.mul hn,_,hk,?_⟩
  rw [←h₅,Nat.cast_mul]
  ring

theorem not_small_one : ¬Small 1 := by
  rintro ⟨m,hm,u,hu,he⟩
  rw [mul_one] at he
  exact odd_half (hm.pow (n := 4)) (by
    rw [Nat.cast_pow,he,mul_div_cancel_left₀ _ two_ne_zero]
    exact hu)

theorem Offset.small (hs : Offset s) : Small s := by
  obtain ⟨u,hu,he⟩ := hs.1
  refine ⟨1,by decide,_,two_int.mul (hu.pow 2),?_⟩
  rw [Nat.cast_one,one_mul,show (4 : ℕ)=2*2 by decide,pow_mul,he]
  ring

theorem Offset.part (hs : Offset s) (hh : 0 < h) (ha : a ∈ roots h) (hn : a^4 ≠ 1) :
    Small (s/(1-a)) := by
  obtain ⟨u,hu,he⟩ := hs.1
  obtain ⟨m,hm,z,hz,hz'⟩ := clears (Or.inr rfl) hh ((mem_roots hh).mp ha) hn
  have hm' : IsIntegral ℤ (m : ℂ) := isIntegral_natCast _
  have ha' : 1-a ≠ 0 := sub_ne_zero.mpr (fun e => hn (by rw [←e,one_pow]))
  refine ⟨_,hm,_,((hm'.pow 3).mul (hu.pow 2)).mul hz,?_⟩
  rw [←mul_div_assoc,div_pow,div_eq_iff (pow_ne_zero _ ha'),mul_pow,
    show s^4 = (2*u)^2 by rw [show 4=2*2 by decide,pow_mul,he]]
  linear_combination -2*(m:ℂ)^3*u^2*hz'

theorem Offset.fourth (hs : Offset s) (hh : 0 < h) (ha : a ∈ roots h)
    (hb : b ∈ roots h) (he : (1-a)*(1-b) = s*(a*b-1)) : a^4 = 1 ∨ b^4 = 1 := by
  by_contra! hn
  have ha' : 1-a ≠ 0 := sub_ne_zero.mpr (fun e => hn.1 (by rw [←e,one_pow]))
  have hb' : 1-b ≠ 0 := sub_ne_zero.mpr (fun e => hn.2 (by rw [←e,one_pow]))
  have hr : s - s/(1-a) - s/(1-b) = 1 := by
    field_simp
    linear_combination -he
  apply not_small_one
  rw [←hr]
  exact (hs.small.sub (hs.part hh ha hn.1)).sub (hs.part hh hb hn.2)

theorem Offset.minus (hs : Offset s) (hh : 0 < h) (hev : Even h)
    (hb : b ∈ roots h) (he : (1-(-1))*(1-b) = s*((-1)*b-1)) : b^4 = 1 := by
  obtain ⟨u,hu,hs'⟩ := hs.2
  have hq : (1- -b)*(1- -b) = 2*(u*(1-b)^2) := by
    have hsq := congrArg (fun x : ℂ => x^2)
      (show s*(1- -b) = -2*(1-b) by linear_combination he)
    linear_combination (u*hsq + (1- -b)^2 * hs')/2
  by_cases hn : b^2 = 1
  · rw [show (4:ℕ)=2*2 by decide,pow_mul,hn,one_pow]
  have ht := (mem_roots hh).mp (Moving.neg_root hh hev hb)
  have hi := hu.mul ((isIntegral_one.sub (integral_root hh ((mem_roots hh).mp hb))).pow 2)
  have := fourth_of_integral hh ht ht (by rwa [neg_sq]) hi hq
  rwa [(show Even 4 by decide).neg_pow] at this

end Polar

end Directions
