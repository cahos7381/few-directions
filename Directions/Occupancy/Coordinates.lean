module

public import Directions.Occupancy.Affine
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Explicit real affine maps and determinants in the plane
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def linearXY (a b c d : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨a * z.re + b * z.im, c * z.re + d * z.im⟩
  map_add' z w := by apply Complex.ext <;> simp only [add_re, add_im] <;> ring
  map_smul' r z := by
    apply Complex.ext <;> simp only [smul_re, smul_im, RingHom.id_apply, smul_eq_mul] <;> ring

theorem linearXY_injective {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    Function.Injective (linearXY a b c d) := by
  intro x y he
  have h1 : a * x.re + b * x.im = a * y.re + b * y.im := congrArg Complex.re he
  have h2 : c * x.re + d * x.im = c * y.re + d * y.im := congrArg Complex.im he
  apply Complex.ext <;> apply mul_left_cancel₀ h
  · linear_combination d * h1 - b * h2
  · linear_combination a * h2 - c * h1

def changeAxes (a b c d s t : ℝ) (h : a * d - b * c ≠ 0) : PlaneMap :=
  (LinearEquiv.ofInjectiveEndo (linearXY a b c d) (linearXY_injective h)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ ℂ ⟨s, t⟩)

@[simp] theorem changeAxes_re (a b c d s t : ℝ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    (changeAxes a b c d s t h z).re = a * z.re + b * z.im + s := by
  change s + (a * z.re + b * z.im) = _
  exact add_comm ..

@[simp] theorem changeAxes_im (a b c d s t : ℝ) (h : a * d - b * c ≠ 0) (z : ℂ) :
    (changeAxes a b c d s t h z).im = c * z.re + d * z.im + t := by
  change t + (c * z.re + d * z.im) = _
  exact add_comm ..

def det (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

def turn (p q r : ℂ) := det (q - p) (r - p)

variable {P : Finset ℂ} {x y z : ℂ}

theorem code_eq_iff_det (hx : x ≠ 0) (hy : y ≠ 0) :
    code x = code y ↔ det x y = 0 := by
  rw [code, code, div_eq_div_iff (by simpa using hx) (by simpa using hy)]
  constructor
  · intro he
    have hi := congrArg Complex.im he
    simp only [mul_im, conj_im, conj_re] at hi
    unfold det
    linarith
  · intro he
    unfold det at he
    apply Complex.ext
    · simp only [mul_re, conj_im, conj_re]; ring
    · simp only [mul_im, conj_im, conj_re]; linarith

theorem collinear_iff_turn (hxy : x ≠ y) (hxz : x ≠ z) :
    Collinear ℝ ({x, y, z} : Set ℂ) ↔ turn x y z = 0 := by
  rw [collinear_iff_code hxy hxz, code_eq_iff_det (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr hxz.symm)]
  rfl

theorem General.turn_ne (hg : General P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : turn x y z ≠ 0 :=
  fun he => hg _ hx _ hy _ hz hxy hxz hyz ((collinear_iff_turn hxy hxz).mpr he)

theorem General.line_card (hg : General P) {a b c : ℝ} (hn : a ≠ 0 ∨ b ≠ 0)
    (he : ∀ z ∈ P, a * z.re + b * z.im + c = 0) : P.card ≤ 2 := by
  by_contra! hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hc
  apply hg.turn_ne hx hy hz hxy hxz hyz
  simp only [turn, det, sub_re, sub_im]
  rcases hn with ha | hb
  · apply mul_left_cancel₀ ha
    linear_combination (z.im - x.im) * (he y hy - he x hx) -
      (y.im - x.im) * (he z hz - he x hx)
  · apply mul_left_cancel₀ hb
    linear_combination (y.re - x.re) * (he z hz - he x hx) -
      (z.re - x.re) * (he y hy - he x hx)

theorem General.two_lines_card (hg : General P) {a b c d e f : ℝ}
    (h1 : a ≠ 0 ∨ b ≠ 0) (h2 : d ≠ 0 ∨ e ≠ 0)
    (he : ∀ z ∈ P, a * z.re + b * z.im + c = 0 ∨ d * z.re + e * z.im + f = 0) :
    P.card ≤ 4 := by
  let Q (z : ℂ) := a * z.re + b * z.im + c = 0
  have hl := (hg.mono (filter_subset Q P)).line_card (c := c) h1
    (fun _ hx => (mem_filter.mp hx).2)
  have hr := (hg.mono (filter_subset (fun z => ¬Q z) P)).line_card (c := f) h2
    (fun z hz => (he z (mem_filter.mp hz).1).resolve_left (mem_filter.mp hz).2)
  have := card_filter_add_card_filter_not (s := P) Q
  omega

end Directions
