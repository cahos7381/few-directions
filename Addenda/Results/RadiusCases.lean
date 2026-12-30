module

public import Addenda.Results.RadiusWindow

/-!
# Fifteen short frequency supports
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

local notation "W" => Conductor.weight
variable {d e i : ℤ}

structure Exclude (j : ℚ) (x z w : ℂ) : Prop where
  nz : j*z ≠ 0
  apart : j*z ≠ conj (j*x)
  total : j*x+j*z ≠ 0
  big : j*x+j*z ≠ conj w
  endpt : j*z ≠ conj w + conj (w*x)
  tip : j*z + w*z ≠ 0
  cross : w*x + w*z ≠ 0
  tail : j*z ≠ conj (w*z)
  imag : w ≠ conj w
  one : w ≠ 0
  left : w*x ≠ 0
  right : w*z ≠ 0

theorem Exclude.major (H : Exclude j x z w) (l : Long b)
    (hd : -1 ≤ d) (hd' : d ≤ 1) :
    W b (b^d) (j*x) + W b b (j*z) ≠ 0 := by
  have h₁ := l.tick_eq (i := 1) (d := d) (by omega) (by omega) (by decide)
    (by decide) (j*x)
  rw [zpow_one] at h₁
  have h₂ : W b b (j*z) = j*z := by rw [Conductor.weight,ite_eq_left rfl,ite_eq_right l.real,sub_zero]
  rw [h₁,h₂]
  interval_cases d <;> simp only [tick,neg_neg,neg_zero,show (-1:ℤ) ≠ 1 by decide,
    show (0:ℤ) ≠ 1 by decide,ite_false,ite_true,sub_zero,zero_sub,zero_add]
  · intro he
    exact H.apart (by linear_combination he)
  · exact H.nz
  exact H.total

theorem Exclude.locate (H : Exclude j x z w) (l : Long b) (hd : -1 ≤ d) (hd' : d ≤ 1)
    (F : Collected j x z w (b^d) b c) : ∃ e : ℤ, -2 ≤ e ∧ e ≤ 2 ∧ c = b^e := by
  by_cases h₁ : W b c w = 0
  · by_cases h₂ : W b (c*b^d) (w*x) = 0
    · have ht := F b
      rw [h₁,h₂,add_zero,add_zero] at ht
      apply l.recover (d := 1) (u := w*z) (by decide) (by decide)
      rw [zpow_one]
      intro he
      rw [he,add_zero] at ht
      exact H.major l hd hd' ht
    exact l.recover hd hd' h₂
  exact l.recover (d := 0) (u := w) (by decide) (by decide) (by simpa only [zpow_zero,mul_one])

theorem Long.row (l : Long b) (hd : -1 ≤ d) (hd' : d ≤ 1) (he : -2 ≤ e) (he' : e ≤ 2)
    (F : Collected j x z w (b^d) b (b^e)) (i : ℤ) (hi : -3 ≤ i) (hi' : i ≤ 3) :
    tick i d (j*x) + tick i 1 (j*z) + tick i e w + tick i (e+d) (w*x) +
      tick i (e+1) (w*z) = 0 := by
  have hF := F (b^i)
  rw [← zpow_add₀ (unit_ne l.unit),show b^e*b=b^(e+1) from by
    rw [zpow_add₀ (unit_ne l.unit),zpow_one]] at hF
  have h₁ := l.tick_eq (d := 1) (by decide) (by decide) hi hi' (j*z)
  rw [zpow_one] at h₁
  rw [h₁,l.tick_eq (by omega) (by omega) hi hi',l.tick_eq (by omega) (by omega) hi hi',
    l.tick_eq (by omega) (by omega) hi hi',l.tick_eq (by omega) (by omega) hi hi'] at hF
  exact hF


theorem Exclude.none (H : Exclude j x z w) (l : Long b) (hd : -1 ≤ d) (hd' : d ≤ 1)
    (F : Collected j x z w (b^d) b c) : False := by
  obtain ⟨e,he,he',rfl⟩ := H.locate l hd hd' F
  have h := l.row hd hd' he he' F
  interval_cases d <;> interval_cases e
  · have hu := h (-2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.one
    linear_combination hu
  · have hu := h (-2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.left
    linear_combination hu
  · have hu := h (0) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.imag
    linear_combination hu
  · have hu := h (2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.right
    linear_combination hu
  · have hu := h (2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.one
    linear_combination hu
  · have hu := h (1) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.tail
    rw [map_mul]
    linear_combination hu
  · have hu := h (1) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.endpt
    rw [map_mul]
    linear_combination hu
  · have hu := h (1) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.tip
    linear_combination hu
  · have hu := h (2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.right
    linear_combination hu
  · have hu := h (3) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.right
    linear_combination hu
  · have hu := h (-2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.one
    linear_combination hu
  · have hu := h (1) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.big
    linear_combination hu
  · have hu := h (0) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.imag
    linear_combination hu
  · have hu := h (2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.cross
    linear_combination hu
  · have hu := h (2) (by decide) (by decide)
    norm_num [tick,-mul_eq_zero] at hu
    apply H.one
    linear_combination hu

end Radius

end Directions
