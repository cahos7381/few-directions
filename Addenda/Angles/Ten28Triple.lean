module

public import Addenda.Angles.Ten28Square

/-!
# The obstruction to three symmetric pairs
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}


def next (a : ℂ) := a^2-2

theorem degenerate (he : a^2+b^2+c^2+2*a*b*c = 1)
    (hf : next a ^ 2 + next b ^ 2 + next c ^ 2 + 2 * next a * next b * next c = 1) :
    (a^2-1)*(b^2-1)*(c^2-1) = 0 := by
  unfold next at hf
  linear_combination (1/6)*hf - ((a^2+b^2+c^2-2*a*b*c-1)/6)*he

theorem same (he : a^2+b^2+c^2+2*a*b*c = 1) (ha : a^2-1 = 0) : b^2 = c^2 := by
  have ht : (b+a*c)^2 = 0 := by linear_combination he + (c^2-1)*ha
  have hg := sq_eq_zero_iff.mp ht
  linear_combination (b-a*c)*hg + c^2*ha

theorem next_impossible (ha : σ a = next a) (hb : σ b = next b) (hc : σ c = next c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (he : a^2+b^2+c^2+2*a*b*c = 1) : False := by
  have hf := congrArg σ he
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat,ha,hb,hc] at hf
  rcases mul_eq_zero.mp (degenerate he hf) with h|h
  · rcases mul_eq_zero.mp h with h|h
    · apply hbc
      apply σ.injective
      rw [hb,hc,next,next,same he h]
    apply hac
    apply σ.injective
    have hg : b^2+a^2+c^2+2*b*a*c = 1 := by linear_combination he
    rw [ha,hc,next,next,same hg h]
  apply hab
  apply σ.injective
  have hg : c^2+a^2+b^2+2*c*a*b = 1 := by linear_combination he
  rw [ha,hb,next,next,same hg h]

theorem forced_sum (ha : σ a = next a) (hb : σ b = next b) (hc : σ c = next c)
    (ht : σ t = next t) (hu : σ u = next u)
    (hr : r ≠ 0) (hab : a ≠ b) (hz : 2-c ≠ 0) (he : t-u = r*(a-b)*(2-c)) :
    t+u = σ r/r*(a+b)*(2+c) := by
  have hf := congrArg σ he
  simp only [map_sub,map_mul,map_ofNat,ht,hu,ha,hb,hc,next] at hf
  apply mul_left_cancel₀ (show t-u ≠ 0 from he.trans_ne
    (mul_ne_zero (mul_ne_zero hr (sub_ne_zero.mpr hab)) hz))
  nth_rw 2 [he]
  rw [show r*(a-b)*(2-c)*(σ r/r*(a+b)*(2+c)) =
    σ r*(a^2-2-(b^2-2))*(2-(c^2-2)) by field_simp; ring]
  linear_combination hf

end Directions.Ten28
