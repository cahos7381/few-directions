/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareSum

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Relative change of a chord and its two children
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ} {m : ℝ}


def span9 (f : ℕ → ℝ) (v i : ℕ) := f ((i-4)*v+9*v)-f ((i-4)*v)

theorem span9_pos (hf : Monotone f) (hv : 0 < v) (h : nine f v i < 1/100) :
    0 < span9 f v i :=
  sub_pos.mpr (flat_pos_span hf (Nat.mul_pos (by decide) hv)
    (h.trans (by norm_num : (1:ℝ)/100 < 1)))

theorem nine_linear (hf : Monotone f) (hv : 0 < v) (hi : 4 ≤ i)
    (h : nine f v i < 1/100) {j : ℕ} (hj : j ≤ v) :
    |f (i*v+j)-f (i*v) - ((j:ℝ)/(9*v))*span9 f v i| ≤
      2*nine f v i*span9 f v i := by
  let a := (i-4)*v
  have he : a+4*v=i*v := by unfold a;rw [←add_mul,Nat.sub_add_cancel hi]
  have h₁ := le_flat f a (by omega : 4*v+j ≤ 9*v)
  have h₂ := le_flat f a (by omega : 4*v ≤ 9*v)
  rw [←add_assoc,he] at h₁
  rw [he] at h₂
  let S := span9 f v i
  have hs : 0 < S := span9_pos hf hv h
  have h₄ : |(f (i*v+j)-f (i*v))/S - (j:ℝ)/(9*v)| ≤ 2*nine f v i := by
    have hh := abs_sub_le
      (rel f a (9*v) (f (i*v+j)) - (↑(4*v+j:ℕ))/(9*v:ℕ)) 0
      (rel f a (9*v) (f (i*v)) - (↑(4*v:ℕ))/(9*v:ℕ))
    rw [sub_zero,zero_sub,abs_neg] at hh
    have hr := hh.trans (add_le_add h₁ h₂)
    rw [←two_mul] at hr
    simp only [rel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
    convert hr using 2
    · unfold S span9 a
      ring
    rfl
  have heq : f (i*v+j)-f (i*v)-((j:ℝ)/(9*v))*span9 f v i =
      ((f (i*v+j)-f (i*v))/S-(j:ℝ)/(9*v))*S := by
    change _ - _ - _*S = _
    rw [sub_mul,div_mul_cancel₀ _ hs.ne']
  rw [heq,abs_mul,abs_of_pos hs]
  exact mul_le_mul_of_nonneg_right h₄ hs.le

theorem nine_span (hf : Monotone f) (hv : 0 < v) (hi : 4 ≤ i)
    (h : nine f v i < 1/100) :
    |f ((i+1)*v) - f (i*v) - span9 f v i/9| ≤ 2*nine f v i*span9 f v i := by
  have hb : (v:ℝ)/(9*v) = 1/9 := by
    have hp : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
    field_simp
  have he := nine_linear hf hv hi h (le_refl v)
  rw [add_mul i 1,one_mul]
  rwa [hb,show 1/9*span9 f v i = span9 f v i/9 by ring] at he

theorem ordinary_lower (hf : Monotone f) (hv : 0 < v) (hi : 4 ≤ i)
    (h : nine f v i < 1/100) :
    span9 f v i ≤ 12*(f ((i+1)*v)-f (i*v)) := by
  have hb := (abs_le.mp (nine_span hf hv hi h)).1
  linarith only [hb,mul_lt_mul_of_pos_right h (span9_pos hf hv h),span9_pos hf hv h]

theorem chord_pos (hf : Monotone f) (hv : 0 < v) (hi : 4 ≤ i)
    (h : nine f v i < 1/100) : 0 < chord f v i := by
  apply div_pos _ (Nat.cast_pos.mpr hv)
  linarith only [ordinary_lower hf hv hi h,span9_pos hf hv h]

theorem ordinary_deviation (hf : Monotone f) (hu : 0 < u) (hi : 4 ≤ i)
    (h : nine f (2*u) i < 1/100) :
    |2*(f (i*(2*u)+u) - f (i*(2*u))) - (f ((i+1)*(2*u)) - f (i*(2*u)))| ≤
      72*nine f (2*u) i*(f ((i+1)*(2*u))-f (i*(2*u))) := by
  have hv : 0 < 2*u := by omega
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  have h₁ := abs_le.mp (nine_span hf hv hi h)
  have h₂ := nine_linear hf hv hi h (by omega : u ≤ 2*u)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (u:ℝ)/(9*(2*u)) = 1/18 by field_simp;ring] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (ordinary_lower hf hv hi h) (nine_nonneg f (2*u) i)
  rw [abs_le] at h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃]

theorem ordinary_step (hf : Monotone f) (hu : 0 < u) (hi : 4 ≤ i)
    (h : nine f (2*u) i < 1/100) :
    |chord f u (2*i)-chord f (2*u) i| ≤ 72*nine f (2*u) i*chord f (2*u) i := by
  have h₁ : (2*i+1)*u = i*(2*u)+u := by ring
  have h₂ : (2*i)*u = i*(2*u) := by ring
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  rw [chord,chord,h₁,h₂,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (f (i*(2*u)+u)-f (i*(2*u))) / u =
    (2*(f (i*(2*u)+u)-f (i*(2*u)))) / (2*(u:ℝ)) by field_simp,
    ←sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2*u by positivity),←mul_div_assoc]
  exact div_le_div_of_nonneg_right (ordinary_deviation hf hu hi h) (by positivity)

theorem chord_split (f : ℕ → ℝ) (hu : 0 < u) (i : ℕ) :
    chord f u (2*i) + chord f u (2*i+1) = 2*chord f (2*u) i := by
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  simp only [chord,show (2*i+1+1)*u=(i+1)*(2*u) by ring,show 2*i*u=i*(2*u) by ring,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

def dev (f : ℕ → ℝ) (m : ℝ) (v i : ℕ) : ℝ := chord f v i / m - 1

theorem dev_step (hf : Monotone f) (hu : 0 < u) (hi : 4 ≤ i)
    (h : nine f (2*u) i < 1/100) (hm : 0 < m) (he : |dev f m (2*u) i| < 1/2) :
    dev f m u (2*i)^2 + dev f m u (2*i+1)^2 ≤
      2*dev f m (2*u) i^2 + 41472*nine f (2*u) i^2 := by
  have hs : dev f m u (2*i)+dev f m u (2*i+1)=2*dev f m (2*u) i := by
    unfold dev
    rw [sub_add_sub_comm,←add_div,chord_split f hu i]
    ring
  have h₁ : chord f (2*u) i/m ≤ 2 := by
    unfold dev at he
    linarith only [(abs_lt.mp he).2]
  have h₂ : |dev f m u (2*i) - dev f m (2*u) i| ≤ 144*nine f (2*u) i := by
    rw [dev,dev,sub_sub_sub_cancel_right,←sub_div,abs_div,abs_of_pos hm]
    have hc := div_le_div_of_nonneg_right (ordinary_step hf hu hi h) hm.le
    rw [mul_div_assoc] at hc
    linarith only [hc,mul_le_mul_of_nonneg_left h₁ (nine_nonneg f (2*u) i)]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  rw [show dev f m u (2*i+1)=2*dev f m (2*u) i-dev f m u (2*i) by linarith only [hs]]
  linarith only [h₃]

end Directions.BandGap.Lift.Polar
