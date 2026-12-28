module

public import Directions.Occupancy.Coordinates
public import Directions.Occupancy.Unbounded

/-!
# Affine normal forms for conics through a general-position set

We only classify real quadratics vanishing on at least five points in
general position. Degenerate fibres are ruled out by elementary line counts.
Completing the square uses explicit nonsingular real affine maps throughout.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def NormalConic (P : Finset ℂ) : Prop :=
  OnEllipse P ∨ ∃ F : PlaneMap, (∀ x ∈ P, Par (F x)) ∨ (∀ x ∈ P, Hyp (F x))

namespace NormalConic

variable {P : Finset ℂ} {a b c d e f : ℝ}

theorem pull {F : PlaneMap} (h : NormalConic (P.image F)) : NormalConic P := by
  rcases h with ⟨G, he⟩ | ⟨G, he | he⟩
  · exact Or.inl ⟨F.trans G, fun x hx => he _ (mem_image_of_mem F hx)⟩
  · exact Or.inr ⟨F.trans G, Or.inl fun x hx => he _ (mem_image_of_mem F hx)⟩
  · exact Or.inr ⟨F.trans G, Or.inr fun x hx => he _ (mem_image_of_mem F hx)⟩

theorem product (hg : General P) (hn : 5 ≤ P.card)
    (he : ∀ x ∈ P, x.re * x.im = a) : NormalConic P := by
  by_cases ha : a = 0
  · subst a
    have hc := hg.two_lines_card (a := 1) (b := 0) (c := 0) (d := 0) (e := 1) (f := 0)
      (Or.inl one_ne_zero) (Or.inr one_ne_zero) (fun x hx => by
        simpa using mul_eq_zero.mp (he x hx))
    omega
  · let F := changeAxes 1 0 0 a⁻¹ 0 0 (by simp [ha])
    refine Or.inr ⟨F, Or.inr fun x hx => ?_⟩
    simp only [Hyp, F, changeAxes_re, changeAxes_im, one_mul, zero_mul, zero_add, add_zero]
    rw [mul_left_comm, he _ hx, inv_mul_cancel₀ ha]

theorem norm_sq_xy (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, pow_two, pow_two]

theorem ellipse (hg : General P) (hn : 5 ≤ P.card) (ha : 0 < a)
    (he : ∀ x ∈ P, x.re ^ 2 + a * x.im ^ 2 = b) : NormalConic P := by
  have hb : 0 < b := by
    by_contra! h
    have hc := hg.line_card (a := 1) (b := 0) (c := 0) (Or.inl one_ne_zero) (by
      intro x hx
      simp only [one_mul, zero_mul, add_zero]
      nlinarith [he _ hx, mul_nonneg ha.le (sq_nonneg x.im)])
    omega
  let F := changeAxes (1 / √b) 0 0 (√a / √b) 0 0 (by
    rw [zero_mul, sub_zero]
    exact (show 0 < 1 / √b * (√a / √b) by positivity).ne')
  refine Or.inl ⟨F, fun x hx => ?_⟩
  have hn' : ‖F x‖ ^ 2 = 1 := by
    simp only [norm_sq_xy, F, changeAxes_re, changeAxes_im, zero_mul, add_zero, zero_add,
      mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    field_simp
    linear_combination he x hx
  nlinarith [norm_nonneg (F x)]

theorem diagonal (hg : General P) (hn : 5 ≤ P.card) (ha : a ≠ 0)
    (he : ∀ x ∈ P, x.re ^ 2 + a * x.im ^ 2 = b) : NormalConic P := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hp : 0 < √(-a) := Real.sqrt_pos.mpr (by linarith)
    let F := changeAxes 1 (√(-a)) 1 (-√(-a)) 0 0 (by linarith)
    apply pull (F := F)
    apply product (a := b) (hg.image_affine F) (by rwa [card_image_of_injective _ F.injective])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [F, changeAxes_re, changeAxes_im, one_mul, add_zero]
    linear_combination he x hx - x.im ^ 2 * Real.sq_sqrt (neg_nonneg.mpr h.le)
  · exact ellipse hg hn h he

theorem aligned (hg : General P) (hn : 5 ≤ P.card)
    (he : ∀ x ∈ P, x.re ^ 2 + a * x.im ^ 2 + b * x.im = c) : NormalConic P := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, add_zero] at he
    by_cases hb : b = 0
    · subst b
      simp only [zero_mul, add_zero] at he
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < P.card by omega)
      have hcard := hg.two_lines_card (a := 1) (b := 0) (c := -z.re)
        (d := 1) (e := 0) (f := z.re) (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by
          intro x hx
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((he x hx).trans (he z hz).symm) with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr (by simp [h]))
      omega
    · let F := changeAxes 1 0 0 (-b) 0 c (by simp [hb])
      refine Or.inr ⟨F, Or.inl fun x hx => ?_⟩
      simp only [Par, F, changeAxes_re, changeAxes_im, one_mul, zero_mul, add_zero, zero_add]
      linear_combination -he x hx
  · let F := changeAxes 1 0 0 1 0 (b / (2 * a)) (by norm_num)
    apply pull (F := F)
    apply diagonal (b := c + b ^ 2 / (4 * a)) (hg.image_affine F)
      (by rwa [card_image_of_injective _ F.injective]) ha
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [F, changeAxes_re, changeAxes_im, zero_mul, one_mul, add_zero, zero_add]
    rw [← he x hx]
    field_simp
    ring

theorem leading (hg : General P) (hn : 5 ≤ P.card) (ha : a ≠ 0)
    (he : ∀ x ∈ P, a * x.re ^ 2 + b * x.re * x.im + c * x.im ^ 2 +
      d * x.re + e * x.im + f = 0) : NormalConic P := by
  let F := changeAxes (2 * a) b 0 1 d 0 (by simp [ha])
  apply pull (F := F)
  apply aligned (a := 4 * a * c - b ^ 2) (b := 4 * a * e - 2 * b * d)
    (c := d ^ 2 - 4 * a * f) (hg.image_affine F) (by rwa [card_image_of_injective _ F.injective])
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  simp only [F, changeAxes_re, changeAxes_im, zero_mul, one_mul, add_zero, zero_add]
  linear_combination 4 * a * he x hx

theorem of_onConic (hg : General P) (hn : 5 ≤ P.card) (hq : OnConic P) : NormalConic P := by
  obtain ⟨a, b, c, d, e, f, hnz, he⟩ := hq
  by_cases ha : a = 0
  · subst a
    by_cases hc : c = 0
    · subst c
      simp only [zero_mul, zero_add, add_zero] at he
      by_cases hb : b = 0
      · subst b
        simp only [zero_mul, zero_add] at he
        by_cases hlin : d ≠ 0 ∨ e ≠ 0
        · have := hg.line_card hlin he
          omega
        push Not at hlin
        obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
        have hf : f = 0 := by simpa [hlin.1, hlin.2] using he x hx
        simp [hlin.1, hlin.2, hf] at hnz
      · let F := changeAxes b 0 0 b e d (by simp [hb])
        apply pull (F := F)
        apply product (a := e * d - b * f) (hg.image_affine F)
          (by rwa [card_image_of_injective _ F.injective])
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        simp only [F, changeAxes_re, changeAxes_im, zero_mul, add_zero, zero_add]
        linear_combination b * he x hx
    · let F := changeAxes 0 1 1 0 0 0 (by norm_num)
      apply pull (F := F)
      apply leading (b := b) (c := 0) (d := e) (e := d) (f := f) (hg.image_affine F)
        (by rwa [card_image_of_injective _ F.injective]) hc
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      simp only [F, changeAxes_re, changeAxes_im, zero_mul, one_mul, add_zero, zero_add]
      linear_combination he x hx
  · exact leading hg hn ha he

end NormalConic

variable {S P : Finset ℂ} {C : ℕ} {p : ℂ}

theorem ellipse_of_conic_core (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hg : General P) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hs : S ⊆ P) (he : OnConic S) (ha : P.card ≤ C * S.card) : OnEllipse S := by
  have := core_size hc hn ha
  rcases NormalConic.of_onConic (hg.mono hs) (by omega) he with he | ⟨F, he⟩
  · exact he
  · exact (exclude_unbounded hc hn hm hs ha F he).elim

theorem conic_core_classification (hc : 0 < C) (hn : coreThreshold C ≤ P.card)
    (hg : General P) (hi : SingleInterior P p) (hm : 5 * (lines P).card ≤ 8 * P.card)
    (hs : S ⊆ P) (he : OnConic S) (ha : P.card ≤ C * S.card) :
    ∃ h, InModel P p h :=
  ellipse_core_classification hc hn hg hi hm hs
    (ellipse_of_conic_core hc hn hg hm hs he ha) ha

end Directions
