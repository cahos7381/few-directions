/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGUpper

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {q x y : ℂ} {H n i : ℕ}

namespace Clearing
variable {a : ℕ}

theorem integral_multiple (hq : IsAlgebraic ℚ q) :
    ∃ a : ℕ, 0 < a ∧ IsIntegral ℤ ((a:ℂ)*q) := by
  obtain ⟨y,hy,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hq).exists_integral_multiple
  refine ⟨y.natAbs,Int.natAbs_pos.mpr hy,?_⟩
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq y with he|he
  · rw [he,Int.cast_natCast] at hi
    exact hi
  rw [he,Int.cast_neg,Int.cast_natCast,neg_mul] at hi
  simpa only [neg_neg] using hi.neg

theorem scale_digit (ha : 0<a) (hx : x∈digits H q n) :
    (a:ℂ)^n*x ∈ digits (a^n*H) ((a:ℂ)*q) n := by
  suffices h : ∀ B : ℕ, a^n*H ≤ B → (a:ℂ)^n*x ∈ digits B ((a:ℂ)*q) n from h _ le_rfl
  induction n generalizing x with
  | zero =>
    rw [digits,mem_singleton] at hx
    intro B _
    simp [hx,digits]
  | succ n ih =>
    intro B hb
    obtain ⟨i,hi,y,hy,rfl⟩ := digit_mem.mp hx
    have hh : a^n*H ≤ B := (Nat.mul_le_mul_right H (Nat.pow_le_pow_right ha
      (Nat.le_succ n))).trans hb
    have hu := Nat.mul_lt_mul_of_pos_left hi (pow_pos ha (n+1))
    refine digit_mem.mpr ⟨a^(n+1)*i,hu.trans_le hb,_,ih hy B hh,?_⟩
    push_cast
    ring

theorem scaled_bound (ha : 0<a) (hi : IsIntegral ℤ ((a:ℂ)*q)) (H n : ℕ) :
    ((digits H q n).card:ℝ) ≤
      2+8*((n:ℝ)*(a^n*H))^((minpoly ℤ ((a:ℂ)*q)).natDegree)*mass ((a:ℂ)*q)^n := by
  have hi' : Function.Injective (fun x : ℂ => (a:ℂ)^n*x) :=
    mul_right_injective₀ (pow_ne_zero n (by positivity : (a:ℂ)≠0))
  have he : (digits H q n).card ≤ (digits (a^n*H) ((a:ℂ)*q) n).card := by
    rw [←card_image_of_injective _ hi']
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact scale_digit ha hx
  have hu := digits_upper_all hi (a^n*H) n
  push_cast at hu
  exact (Nat.cast_le.mpr he).trans hu

private theorem numeric {M : ℝ} {d : ℕ} (ha : 0<a) (hm : 0<M) (hn : 0<n) :
    2+8*((n:ℝ)*(a^n*n^3))^d*M^n ≤ (10*((16:ℝ)*a)^d*(1+M))^n := by
  have h₁ : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
  have h₂ : (n:ℝ)*(a^n*n^3) ≤ ((16:ℝ)*a)^n := by
    calc
      _ = (n:ℝ)^4*a^n := by ring
      _ ≤ ((2:ℝ)^n)^4*a^n := by gcongr
      _ = _ := by rw [←pow_mul,mul_comm n, pow_mul,mul_pow];norm_num
  let B := ((16:ℝ)*a)^d*(1+M)
  have hb : 1≤B := by
    have ha' : (1:ℝ)≤a := by exact_mod_cast ha
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have hu : ((n:ℝ)*(a^n*n^3))^d*M^n ≤ B^n := by
    unfold B
    rw [mul_pow _ (1+M),←pow_mul,mul_comm d,pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ _)
      (pow_le_pow_left₀ hm.le (by linarith) _) (by positivity) (by positivity)
  calc
    _ ≤ 10*B^n := by linarith [one_le_pow₀ (n:=n) hb]
    _ ≤ 10^n*B^n := mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne')
      (pow_nonneg (zero_le_one.trans hb) _)
    _ = _ := by unfold B;rw [←mul_pow,←mul_assoc]

end Clearing

/-- The alphabet may grow cubically with the word length at any fixed
algebraic parameter. -/
theorem digits_exponential (q : ℂ) (hq : IsAlgebraic ℚ q) :
    ∃ C : ℝ, 1<C ∧ ∀ n : ℕ, ((digits (n^3) q n).card:ℝ) ≤ C^n := by
  obtain ⟨a,ha,hi⟩ := Clearing.integral_multiple hq
  let d := (minpoly ℤ ((a:ℂ)*q)).natDegree
  let M := mass ((a:ℂ)*q)
  have hm : 0<M := mass_positive hi
  refine ⟨10*((16:ℝ)*a)^d*(1+M),?_,?_⟩
  · have ha' : (1:ℝ)≤a := by exact_mod_cast ha
    have hu := one_le_pow₀ (n:=d) (by linarith : (1:ℝ) ≤ 16*a)
    exact one_lt_mul_of_le_of_lt (by linarith) (by linarith)
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [digits]
  have hh := Clearing.scaled_bound ha hi (n^3) n
  push_cast at hh
  exact hh.trans (Clearing.numeric ha hm hn)

end ComplexGap


end Directions.Critical
