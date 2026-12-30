module

public import Addenda.Angles.Ten28Data

/-!
# Two-level bound for a symmetric sample
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


theorem distance_gap (he : (2-a)*(k*t+r) = 1) (hf : (2-b)*(k*u+r) = 1) :
    k*(2-a)*(2-b)*(t-u) = a-b := by
  linear_combination (2-b)*he-(2-a)*hf

theorem rule (ho : Odd h) (ha : Index h σ a) (hb : Index h σ b) (hc : Index h σ c)
    (ht : Index h σ t) (hu : Index h σ u) (hv : Index h σ v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hk : k ≠ 0)
    (he : (2-a)*(k*t+r) = 1) (hf : (2-b)*(k*u+r) = 1) (hg : (2-c)*(k*v+r) = 1) :
    False := by
  have hz := left_ne_zero_of_mul (he.trans_ne one_ne_zero)
  have hz' := left_ne_zero_of_mul (hf.trans_ne one_ne_zero)
  have hz'' := left_ne_zero_of_mul (hg.trans_ne one_ne_zero)
  let m := k*(2-a)*(2-b)*(2-c)
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hk hz) hz') hz''
  apply triple ho ha hb hc ht hu hv hab hac hbc hz hz' hz'' (inv_ne_zero hm)
  · apply mul_left_cancel₀ hm
    rw [mul_assoc m⁻¹,mul_inv_cancel_left₀ hm]
    unfold m
    linear_combination (2-c)*distance_gap he hf
  · apply mul_left_cancel₀ hm
    rw [mul_assoc m⁻¹,mul_inv_cancel_left₀ hm]
    unfold m
    linear_combination (2-b)*distance_gap he hg
  apply mul_left_cancel₀ hm
  rw [mul_assoc m⁻¹,mul_inv_cancel_left₀ hm]
  unfold m
  linear_combination (2-a)*distance_gap hf hg

theorem axis_slot (hw : w ≠ 0) (hy : y ≠ 0) (hc : c = a*w^2) :
    slot a b c y = a*w*tr (y/w)+b := by
  rw [hc,tr,slot]
  field_simp
  ring

theorem Sample.levels (s : Sample Y h a b c) (hw : w^h = 1) (hc : c = a*w^2) :
    (Y.image (read a b c)).card ≤ 2 := by
  obtain ⟨σ,hs⟩ := square s.odd
  have hw' := root_ne s.odd hw
  have H (y) (hy : y ∈ Y) : Index h σ (read a b c y) ∧ Index h σ (tr (y/w)) ∧
      (2-read a b c y)*(a*w*tr (y/w)+b) = 1 := by
    rw [←axis_slot hw' (s.ne hy) hc]
    exact ⟨(s.level hs hy).1,index s.odd hs (by rw [div_pow,s.root y hy,hw,div_one]),
      (s.level hs hy).2⟩
  by_contra! he
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  obtain ⟨h₁,h₂,h₃⟩ := H x hx
  obtain ⟨h₄,h₅,h₆⟩ := H y hy
  obtain ⟨h₇,h₈,h₉⟩ := H z hz
  exact rule s.odd h₁ h₄ h₇ h₂ h₅ h₈ hij hik hjk (mul_ne_zero s.first hw') h₃ h₆ h₉

end Directions.Ten28
