/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeGap

public import Lift30.Background.Rigidity.Escape28LanternEscape

/-!
# A positive fraction in one arithmetic window is impossible

An affine chart sends the two real coordinates of number field elements into the row.
Its translation may vary arbitrarily. The linear part may vary if its inverse remains
uniformly bounded. No bound on the distinguished real embedding is imposed here.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Classical

namespace Directions.LatticeGap

open BandGap.Escape28.Shift

variable {K : Type*} [Field K] [NumberField K] {σ : K →ₐ[ℚ] ℝ}
  {D : ℕ} {B : ℝ}

structure Chart where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  inv : a*d-b*c ≠ 0

def Chart.loss (C : Chart) : ℝ :=
  max (|C.d|+|C.b|) (|C.a|+|C.c|) / |C.a*C.d-C.b*C.c|

def Chart.realizes (C : Chart) (σ : K →ₐ[ℚ] ℝ) (D : ℕ) (B : ℝ) (Y : Finset ℂ) : Prop :=
  ∃ t : ℂ, ∀ p ∈ Y, ∃ x y : K,
    Controlled σ D B x ∧ Controlled σ D B y ∧
    p.re = t.re + C.a*σ x + C.b*σ y ∧ p.im = t.im + C.c*σ x + C.d*σ y

private theorem lin_bound (s t u v : ℝ) :
    |s*u-t*v| ≤ (|s|+|t|)*max |u| |v| := by
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _))

theorem Chart.pullback (C : Chart) {u v x y : ℝ}
    (hu : u = C.a*x + C.b*y) (hv : v = C.c*x + C.d*y) :
    max |x| |y| ≤ C.loss * max |u| |v| := by
  have hpos := abs_pos.mpr C.inv
  have hmax : 0 ≤ max |u| |v| := (abs_nonneg _).trans (le_max_left ..)
  have h₁ : (C.a*C.d-C.b*C.c)*x = C.d*u-C.b*v := by rw [hu,hv]; ring
  have h₂ : (C.a*C.d-C.b*C.c)*y = C.a*v-C.c*u := by rw [hu,hv]; ring
  unfold Chart.loss
  rw [div_mul_eq_mul_div]
  apply max_le
  · apply (le_div_iff₀ hpos).mpr
    rw [mul_comm, ← abs_mul,h₁]
    exact (lin_bound ..).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hmax)
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm, ← abs_mul,h₂]
  have h := lin_bound C.a C.c v u
  rw [max_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hmax)

theorem Chart.four {C : Chart} {Y : Finset ℂ} (hr : C.realizes σ D B Y)
    {e f : ℂ × ℂ} (he : e ∈ Y ×ˢ Y) (hf : f ∈ Y ×ˢ Y) :
    ∃ x y : K, Controlled σ D (4*B) x ∧ Controlled σ D (4*B) y ∧
      (delta e).re - (delta f).re = C.a*σ x + C.b*σ y ∧
      (delta e).im - (delta f).im = C.c*σ x + C.d*σ y := by
  obtain ⟨t,hr⟩ := hr
  obtain ⟨x₁,y₁,hx₁,hy₁,hr₁,hi₁⟩ := hr _ (mem_product.mp he).2
  obtain ⟨x₂,y₂,hx₂,hy₂,hr₂,hi₂⟩ := hr _ (mem_product.mp he).1
  obtain ⟨x₃,y₃,hx₃,hy₃,hr₃,hi₃⟩ := hr _ (mem_product.mp hf).2
  obtain ⟨x₄,y₄,hx₄,hy₄,hr₄,hi₄⟩ := hr _ (mem_product.mp hf).1
  refine ⟨_,_,hx₁.four hx₂ hx₃ hx₄,hy₁.four hy₂ hy₃ hy₄,?_,?_⟩
  · simp only [delta,Complex.sub_re,hr₁,hr₂,hr₃,hr₄,map_sub]
    ring
  simp only [delta,Complex.sub_im,hi₁,hi₂,hi₃,hi₄,map_sub]
  ring

theorem Chart.discrete (σ : K →ₐ[ℚ] ℝ) (hD : 0 < D) (hB : 0 ≤ B) (L : ℝ) :
    ∃ H : ℕ, ∀ (C : Chart), C.loss ≤ L → ∀ Y, C.realizes σ D B Y →
      apart ((Y ×ˢ Y).image delta) H := by
  obtain ⟨H,hH⟩ := exists_nat_gt (cost σ D (4*B) * L)
  have hc := cost_nonneg σ D (show 0 ≤ 4*B by positivity)
  refine ⟨H,?_⟩
  intro C hC Y hr u hu v hv hne
  obtain ⟨e,he,rfl⟩ := mem_image.mp hu
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
  obtain ⟨x,y,hx,hy,hu,hv⟩ := Chart.four hr he hf
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    simp only [hh.1,hh.2,map_zero,mul_zero,add_zero] at hu hv
    exact hne (Complex.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv))
  have hm : 1 ≤ cost σ D (4*B) * max |σ x| |σ y| := by
    rcases hxy with hn|hn
    · exact (hx.gap hD hn).trans (mul_le_mul_of_nonneg_left (le_max_left ..) hc)
    exact (hy.gap hD hn).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hc)
  have ht := hm.trans (mul_le_mul_of_nonneg_left (C.pullback hu hv) hc)
  rw [← mul_assoc] at ht
  have hH' := (mul_le_mul_of_nonneg_left hC hc).trans hH.le
  have hw := ht.trans (mul_le_mul_of_nonneg_right hH' ((abs_nonneg _).trans (le_max_left ..)))
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),le_max_iff] at hw
  exact hw

end Directions.LatticeGap

namespace Directions.BandGap.Escape28.Shift

open LatticeGap

variable {K : Type*} [Field K] [NumberField K] {D : ℕ} {B : ℝ}
    {F : ℕ → Finset ℂ} {m : ℤ → ℕ} {W A : ℕ}

theorem Samples.no_lattice_uniform (h : Samples F m W A) (σ : K →ₐ[ℚ] ℝ)
    (hD : 0 < D) (hB : 0 ≤ B) (L : ℝ) (q : ℕ) :
    ∀ᶠ T in atTop, ∀ (C : Chart), C.loss ≤ L →
      ∀ Y ⊆ F T, C.realizes σ D B Y → q*Y.card < (F T).card := by
  obtain ⟨H,hH⟩ := Chart.discrete σ hD hB L
  filter_upwards [h.no_discrete (q^2) H] with T ht C hc Y hY hr
  by_contra! hn
  apply ht (Y ×ˢ Y) (product_subset_product hY hY) _ (hH C hc Y hr)
  rw [card_product,← sq,← mul_pow]
  exact Nat.pow_le_pow_left hn 2

theorem Samples.no_lattice (h : Samples F m W A) (σ : K →ₐ[ℚ] ℝ)
    (hD : 0 < D) (hB : 0 ≤ B) (C : Chart) (q : ℕ) :
    ∀ᶠ T in atTop, ∀ Y ⊆ F T, C.realizes σ D B Y → q*Y.card < (F T).card := by
  filter_upwards [h.no_lattice_uniform σ hD hB C.loss q] with T ht
  exact ht C le_rfl

end Directions.BandGap.Escape28.Shift
