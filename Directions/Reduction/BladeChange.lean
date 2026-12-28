module

public import Directions.Reduction.BladeKernel

/-!
# The two-component linear test in arbitrary affine coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blade

open scoped Classical
open Wiring Jet Polynomial
variable {P A : Finset ℂ} {x y z p q a b : ℂ} {t c d u v : ℝ} {n m k : ℕ}
  {W : ℂ → ℝ[X]}


def cov (F : PlaneMap) (U V : ℂ → ℝ) (e x : ℂ) :=
  U (F x) * (F.linear e).re + V (F x) * (F.linear e).im

theorem cov_diff (F : PlaneMap) (U V : ℂ → ℝ) (a x y : ℂ) :
    (x.re-y.re)*cov F U V 1 a + (x.im-y.im)*cov F U V I a =
      ((F x).re-(F y).re)*U (F a) + ((F x).im-(F y).im)*V (F a) := by
  have h (z : ℂ) : (F z).re = z.re*(F.linear 1).re + z.im*(F.linear I).re + (F 0).re ∧
      (F z).im = z.re*(F.linear 1).im + z.im*(F.linear I).im + (F 0).im := by
    constructor
    · simpa only [add_re,smul_re,smul_eq_mul] using congrArg Complex.re (affine_coords F z)
    · simpa only [add_im,smul_im,smul_eq_mul] using congrArg Complex.im (affine_coords F z)
  rw [(h x).1,(h x).2,(h y).1,(h y).2]
  unfold cov
  ring

theorem pull {F : PlaneMap} (hk : Kernel (P.image F)) : Kernel P := by
  obtain ⟨U,V,⟨p,hp,h⟩,he⟩ := hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  refine ⟨cov F U V 1,cov F U V I,⟨a,ha,?_⟩,?_⟩
  · by_contra! hz
    obtain ⟨x,hx⟩ := F.surjective (F 0 + 1)
    obtain ⟨y,hy⟩ := F.surjective (F 0 + I)
    have hu := cov_diff F U V a x 0
    have hv := cov_diff F U V a y 0
    rw [hz.1,hz.2,hx] at hu
    rw [hz.1,hz.2,hy] at hv
    simp at hu hv
    exact h.elim (fun h => h hu.symm) (fun h => h hv.symm)
  intro x hx y hy
  have hh := he _ (mem_image_of_mem F hx) _ (mem_image_of_mem F hy)
  linear_combination hh + cov_diff F U V x x y + cov_diff F U V y x y

theorem change (F : PlaneMap) : Kernel (P.image F) ↔ Kernel P := by
  refine ⟨pull,fun h => pull (F := F.symm) ?_⟩
  rwa [image_affine_symm]

theorem test (hg : General P) (hn : 3 ≤ P.card) : Kernel P ↔ OnConic P := by
  obtain ⟨F,hF⟩ := shear_separates P
  rw [← change F,kernel_iff ⟨hg.image_affine F,hF⟩
    (by rw [card_image_of_injective _ F.injective];omega)]
  exact ⟨OnConic.pull,fun h => h.image_affine F⟩

end Blade

end Directions
