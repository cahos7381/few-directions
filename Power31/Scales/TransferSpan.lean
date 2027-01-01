/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareGains

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Quantitative brackets at a retained rank
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem span_lower (hf : Monotone f) (hv : 0 < v) (h : nine f v i < 1/100)
    (hy : (i-4)*v ≤ y) (hy' : y+v ≤ (i-4)*v+9*v) :
    span9 f v i ≤ 12*(f (y+v)-f y) := by
  let a := (i-4)*v
  let t := y-a
  have ht : a+t = y := Nat.add_sub_of_le hy
  have he : a+(t+v) = y+v := by rw [←add_assoc,ht]
  have h₁ := le_flat f a (by unfold t a;omega : t ≤ 9*v)
  have h₂ := le_flat f a (by unfold t a;omega : t+v ≤ 9*v)
  rw [ht] at h₁
  rw [he] at h₂
  have hp : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have h₃ : ((t+v:ℕ):ℝ)/(9*v:ℕ) = (t:ℝ)/(9*v:ℕ) + 1/9 := by
    push_cast
    field_simp
  rw [h₃] at h₂
  have hs : 1/12 ≤ rel f a (9*v) (f (y+v)) - rel f a (9*v) (f y) := by
    change flat f a (9*v) < 1/100 at h
    linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,h]
  rw [rel,rel,←sub_div,sub_sub_sub_cancel_right] at hs
  change 1/12 ≤ (f (y+v)-f y)/span9 f v i at hs
  rw [le_div_iff₀ (span9_pos hf hv h)] at hs
  linarith only [hs]

theorem span_upper (hf : Monotone f) (_hv : 0 < v) {z : ℕ}
    (hy : (i-4)*v ≤ y) (hz : z ≤ (i-4)*v+9*v) :
    f z - f y ≤ span9 f v i :=
  sub_le_sub (hf hz) (hf hy)

theorem chord_scaled (f : ℕ → ℝ) (hv : 0 < v) (i : ℕ) :
    v*chord f v i = f ((i+1)*v)-f (i*v) :=
  mul_div_cancel₀ _ (by exact_mod_cast hv.ne')

def rate (f : ℕ → ℝ) (V x : ℕ) := chord f V (x/V)

structure CoversRange (M : ℕ) (f : ℕ → ℝ) (x v : ℕ) (m : ℝ) : Prop where
  left : v ≤ x
  right : x+v < M
  before : v*m ≤ 24*(f x - f (x-v))
  after : v*m ≤ 24*(f (x+v) - f x)
  whole : f (x+v) - f (x-v) ≤ 24*v*m

theorem range_at {m : ℝ} (hf : Monotone f) (hv : 0 < v) (hi : inside M v (x/v))
    (h : nine f v (x/v) < 1/100) (h₁ : m ≤ 2*chord f v (x/v))
    (h₂ : chord f v (x/v) ≤ 2*m) : CoversRange M f x v m := by
  have hi₁ : 4 ≤ x/v := hi.1
  have hi₂ := hi.2
  obtain ⟨hxl,hxr⟩ := cell_bounds x hv
  have he : (x/v-4)*v + 4*v = x/v*v := by rw [←add_mul,Nat.sub_add_cancel hi₁]
  rw [add_mul] at hi₂ hxr
  change (x/v-4)*v + 4*v = x/v*v at he
  have hl : (x/v-4)*v ≤ x-v := by omega
  have hr : x+v ≤ (x/v-4)*v+9*v := by omega
  have h₃ := span_lower hf hv h (show (x/v-4)*v ≤ x by omega) hr
  have h₄ := span_lower hf hv h hl (by omega)
  rw [Nat.sub_add_cancel (show v ≤ x by omega)] at h₄
  have h₅ := span_upper (i:=x/v) hf hv hl hr
  have h₆ := span_upper (i:=x/v) hf hv (show (x/v-4)*v ≤ (x/v)*v by omega)
    (by rw [add_mul];omega : (x/v+1)*v ≤ (x/v-4)*v+9*v)
  have h₇ := ordinary_lower hf hv hi₁ h
  have h₈ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg v)
  have h₉ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg v)
  have hb := chord_scaled f hv (x/v)
  exact ⟨by omega,by omega,by linarith only [h₄,h₆,h₈,hb],by linarith only [h₃,h₆,h₈,hb],
    by linarith only [h₅,h₇,h₉,hb]⟩

theorem SafePath.rate_pos (hs : SafePath M b r s f x) (hr : r ≤ s) :
    0 < rate f (2^s*b) x := (hs s (mem_Icc.mpr ⟨hr,le_rfl⟩)).2.2.2.1

theorem SafePath.covers (hs : SafePath M b r s f x) (hf : Monotone f)
    (hb : 0 < b) (ht : t ∈ Icc r s) :
    CoversRange M f x (2^t*b) (rate f (2^s*b) x) := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅⟩ := hs t ht
  exact range_at hf (by positivity) ⟨h₁,h₂⟩ h₃ h₄ h₅

theorem select_width (hr : r ≤ s) (hl : 2^r*b ≤ u) (hu : u ≤ 2^s*b) :
    ∃ t ∈ Icc r s, u ≤ 2^t*b ∧ 2^t*b ≤ 2*u := by
  have h : ∃ t : ℕ, r ≤ t ∧ u ≤ 2^t*b := ⟨s,hr,hu⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec h
  have h₃ := Nat.find_min' h ⟨hr,hu⟩
  refine ⟨Nat.find h,mem_Icc.mpr ⟨h₁,h₃⟩,h₂,?_⟩
  rcases h₁.eq_or_lt with he|he
  · rw [←he]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find h ≠ 0)
  have hz : 2^j*b < u :=
    lt_of_not_ge fun h' => (Nat.find_min h (by omega : j < Nat.find h)) ⟨by omega,h'⟩
  rw [hj,pow_succ',mul_assoc]
  omega

theorem SafePath.scale (hs : SafePath M b r s f x) (hf : Monotone f)
    (hb : 0 < b) (hr : r ≤ s) (hl : 2^r*b ≤ u) (hu : u ≤ 2^s*b) :
    ∃ v, u ≤ v ∧ v ≤ 2*u ∧ CoversRange M f x v (rate f (2^s*b) x) := by
  obtain ⟨t,ht,h₁,h₂⟩ := select_width hr hl hu
  exact ⟨2^t*b,h₁,h₂,hs.covers hf hb ht⟩

end Directions.BandGap.Lift.Polar
