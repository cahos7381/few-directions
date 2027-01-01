/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderWarp

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

open Directions.Critical.System

/-! On a pencil, any strictly increasing change of positive radii preserves
the direction comparisons. For a pair of geometric progressions, use the
same signed real power on both axes. -/

def CompatibleScale (A B : Finset ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ x, Middle A x → ∀ y, Middle B y → ∀ u, Middle A u → ∀ v, Middle B v →
    signReal (x*y-u*v) = signReal (f x*g y-f u*g v)

theorem pencil_scale {A B : Finset ℝ} {f : ℝ → ℝ} (hf : Warp A B f) :
    CompatibleScale A {1} f id := by
  have step (x y : ℝ) (hx : Middle A x) (hy : Middle {1} y) :
      Middle A (x*y) ∧ f (x*y) = f x * id y := by
    simp only [Middle,mem_singleton,neg_eq_iff_eq_neg] at hy
    rcases hy with rfl|rfl|rfl
    · simp [Middle,hf.zero]
    · simp [hx]
    simp [hx.neg,hf.odd x]
  intro x hx y hy u hu v hv
  obtain ⟨h₁,e₁⟩ := step x y hx hy
  obtain ⟨h₂,e₂⟩ := step u v hu hv
  rw [hf.sign h₁ h₂,e₁,e₂]

namespace Stretch

def power (w x : ℝ) : ℝ := signReal x * |x| ^ w

theorem odd (w : ℝ) : Function.Odd (power w) := by
  intro x
  have hs : signReal (-x) = -signReal x := by
    rw [←neg_one_mul x,sign_mul,signReal_neg.mpr (by norm_num),neg_one_mul]
  simp [power,hs]

theorem mul (w x y : ℝ) : power w (x*y) = power w x * power w y := by
  rw [power,power,power,sign_mul,Int.cast_mul,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

theorem pow_nonneg {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) : power w x = x ^ w := by
  rcases hx.eq_or_lt with he|he
  · rw [←he,power,signReal_zero.mpr rfl,Int.cast_zero,zero_mul,Real.zero_rpow hw.ne']
  rw [power,signReal_pos.mpr he,Int.cast_one,one_mul,abs_of_pos he]

theorem mono {w : ℝ} (hw : 0 < w) : StrictMono (power w) := by
  intro x y h
  rcases le_or_gt 0 x with hx|hx
  · rw [pow_nonneg hw hx,pow_nonneg hw (hx.trans h.le)]
    exact Real.rpow_lt_rpow hx h hw
  have hxn : power w x < 0 := by
    have hn : 0 < power w (-x) := by
      rw [pow_nonneg hw (neg_pos.mpr hx).le]
      exact Real.rpow_pos_of_pos (neg_pos.mpr hx) w
    rwa [odd,neg_pos] at hn
  rcases le_or_gt 0 y with hy|hy
  · rw [pow_nonneg hw hy]
    exact hxn.trans_le (Real.rpow_nonneg hy _)
  rw [←neg_lt_neg_iff,←odd w y,←odd w x,pow_nonneg hw (neg_pos.mpr hy).le,
    pow_nonneg hw (neg_pos.mpr hx).le]
  exact Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg h) hw

theorem compatible (A B : Finset ℝ) {w : ℝ} (hw : 0 < w) :
    CompatibleScale A B (power w) (power w) := by
  intro x _ y _ u _ v _
  rw [←mul,←mul]
  exact sign_diff (mono hw).lt_iff_lt.symm (mono hw).lt_iff_lt.symm

theorem stretch {q t : ℝ} (hq : 1 < q) (ht : 1 < t) (n : ℕ) :
    Warp (powers q n) (powers t n) (power (Real.log t / Real.log q)) := by
  have hw := div_pos (Real.log_pos ht) (Real.log_pos hq)
  have hp := zero_lt_one.trans hq
  refine ⟨Pos.powers hq _,Pos.powers ht _,by rw [powers_card hq,powers_card ht],
    odd _,?_,(mono hw).strictMonoOn _⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨i,hi,?_⟩
  rw [pow_nonneg hw (_root_.pow_nonneg hp.le _),←Real.rpow_natCast_mul hp.le,
    mul_comm (i:ℝ),Real.rpow_mul_natCast hp.le,Real.rpow_def_of_pos hp,
    mul_div_cancel₀ _ (Real.log_pos hq).ne',Real.exp_log (zero_lt_one.trans ht)]

end Stretch

end OrderTypes

end Directions.Critical
