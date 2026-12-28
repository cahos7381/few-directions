module

public import Directions.Occupancy.Concurrency

/-!
# Returning a conic to the original coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

def quadValue (a b c d e f : ℝ) (z : ℂ) : ℝ :=
  a * z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 + d * z.re + e * z.im + f

theorem quadValue_zero {a b c d e f : ℝ} (h : ∀ z, quadValue a b c d e f z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h I
  have h4 := h (-I)
  have h5 := h (1 + I)
  norm_num [quadValue] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, h0⟩

theorem quadValue_affine (F : PlaneMap) (a b c d e f : ℝ) :
    ∃ a' b' c' d' e' f', ∀ z, quadValue a b c d e f (F z) = quadValue a' b' c' d' e' f' z := by
  let U := F.linear 1
  let V := F.linear I
  let W := F 0
  let pol (x y : ℂ) := 2 * a * x.re * y.re + b * (x.re * y.im + y.re * x.im) +
    2 * c * x.im * y.im
  refine ⟨quadValue a b c 0 0 0 U, pol U V, quadValue a b c 0 0 0 V,
    pol U W + d * U.re + e * U.im, pol V W + d * V.re + e * V.im, quadValue a b c d e f W, ?_⟩
  intro z
  rw [affine_coords F z]
  simp only [quadValue, pol, U, V, W, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem OnConic.pull {P : Finset ℂ} {F : PlaneMap} (h : OnConic (P.image F)) :
    OnConic P := by
  obtain ⟨a, b, c, d, e, f, hn, hv⟩ := h
  obtain ⟨a', b', c', d', e', f', he⟩ := quadValue_affine F a b c d e f
  refine ⟨a', b', c', d', e', f', ?_, fun x hx => (he x).symm.trans (hv _ (mem_image_of_mem F hx))⟩
  by_contra! hz
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
  have hall : ∀ z, quadValue a b c d e f z = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := F.surjective z
    rw [he]
    simp [quadValue]
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := quadValue_zero hall
  simp at hn

theorem OnConic.image_affine {P : Finset ℂ} (h : OnConic P) (F : PlaneMap) :
    OnConic (P.image F) := OnConic.pull (F := F.symm) (by rwa [image_affine_symm])

end Directions
