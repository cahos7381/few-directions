/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.Swing

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

variable {s d x y c D H U : ℝ} {m : ℕ} {F : ℝ → ℝ}

/-- A triangular averaging kernel made out of two finite uniform sums.
The average of the second differences telescopes in both variables. -/
theorem swing_telescope (F : ℝ → ℝ) (s d : ℝ) (m : ℕ) :
    (∑ p ∈ range m, ∑ q ∈ range m, swing F (s+((p:ℝ)-q)*d) d) =
      swing F s (m*d) := by
  let G := fun (p q : ℕ) => F (s+((p:ℝ)-q)*d)
  have he : ∀ p q : ℕ, swing F (s+((p:ℝ)-q)*d) d =
      (G (p+1) q - G p q) - (G (p+1) (q+1) - G p (q+1)) := by
    intro p q
    unfold swing G
    push_cast
    rw [show s+(p+1-(q:ℝ))*d=s+((p:ℝ)-q)*d+d by ring,
      show s+(p+1-((q:ℝ)+1))*d=s+((p:ℝ)-q)*d by ring,
      show s+(p-((q:ℝ)+1))*d=s+((p:ℝ)-q)*d-d by ring]
    ring
  have hh : ∀ p : ℕ, (∑ q ∈ range m, swing F (s+((p:ℝ)-q)*d) d) =
      (G (p+1) 0-G p 0) - (G (p+1) m-G p m) := by
    intro p
    simp only [he]
    exact sum_range_sub' (fun q => G (p+1) q-G p q) m
  simp only [hh]
  rw [sum_sub_distrib,sum_range_sub (fun p => G p 0),sum_range_sub (fun p => G p m)]
  simp only [G,Nat.cast_zero,sub_zero,sub_self,zero_mul,add_zero,zero_sub,neg_mul,←sub_eq_add_neg,
    swing]
  ring

def orient (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

theorem orient_le (x y : ℝ) : orient x * y ≤ |y| := by
  unfold orient
  split
  · rw [one_mul];exact le_abs_self _
  rw [neg_one_mul];exact neg_le_abs _

theorem orient_bound (hc : 1/16 ≤ c) (he : |c*x-y| ≤ D) :
    |x|/16-D ≤ orient x*y := by
  unfold orient
  split
  next hx =>
    rw [abs_of_nonneg hx]
    linarith only [mul_le_mul_of_nonneg_right hc hx,abs_le.mp he]
  next hx =>
    have h := le_of_not_ge hx
    rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonneg_right hc (neg_nonneg.mpr h),abs_le.mp he]

theorem swing_average (hm : 0 < m) (hd : 0 ≤ d) (hm' : m*d ≤ H)
    (h : ∀ z : ℝ, |z| ≤ H → ∃ c : ℝ, 1/16 ≤ c ∧ |c*swing F s d - swing F (s+z) d| ≤ D)
    (hu : |swing F s (m*d)| ≤ U) :
    |swing F s d| ≤ 16*(U/(m:ℝ)^2 + D) := by
  let x := swing F s d
  have ht : ∀ p ∈ range m, ∀ q ∈ range m,
      |x|/16-D ≤ orient x * swing F (s+((p:ℝ)-q)*d) d := by
    intro p hp q hq
    have hp' : (p:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hp).le
    have hq' : (q:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hq).le
    have h₁ : |((p:ℝ)-q)*d| ≤ H := by
      rw [abs_mul,abs_of_nonneg hd]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) hm'
      rw [abs_le]
      constructor <;> linarith only [hp',hq',Nat.cast_nonneg p (α:=ℝ),Nat.cast_nonneg q (α:=ℝ)]
    obtain ⟨c,hc,he⟩ := h _ h₁
    exact orient_bound hc he
  have hh := sum_le_sum fun p hp => sum_le_sum (ht p hp)
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_sum,swing_telescope] at hh
  have hv := hh.trans ((orient_le x _).trans hu)
  have he : |x|/16-D ≤ U/(m:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hv]
  change |x| ≤ _
  linarith only [he]

end Directions.BandGap.Lift.Polar
