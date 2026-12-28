module

public import Directions.Conic.WireAfter

/-!
# An even regular polygon with pairwise distinct abscissas
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}
theorem shear_zero (P : Finset ℂ) :
    ∃ F : PlaneMap, F 0=0 ∧ (∀ x, F (-x) = -F x) ∧ (∀ x, (F x).im=x.im) ∧
      Set.InjOn Complex.re (↑(P.image F) : Set ℂ) := by
  let slopes := (P ×ˢ P).image (fun p => (p.2.re - p.1.re) / (p.1.im - p.2.im))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset slopes
  let F := changeAxes 1 t 0 1 0 0 (by norm_num)
  refine ⟨F,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [F,changeAxes_re,changeAxes_im]
  · intro x
    apply Complex.ext <;> simp [F,changeAxes_re,changeAxes_im];ring
  · intro x
    simp [F,changeAxes_im]
  intro x hx y hy he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  simp only [F, changeAxes_re, one_mul, add_zero] at he
  by_cases h : u.im = v.im
  · rw [h] at he
    exact congrArg F (Complex.ext (add_right_cancel he) h)
  · exfalso
    apply ht
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩,
      (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)⟩


structure Seed (A : Finset ℂ) (F : PlaneMap) (h : ℕ) : Prop where
  reg : Regular A
  symm : SymmetricAtZero A
  nz : 0∉A
  image : A=(roots h).image F
  imag : ∀ x, (F x).im=x.im
  size : A.card=h
  dirs : (lines A).card=h

theorem seed (hh : 6≤h) (he : Even h) : ∃ A F, Seed A F h := by
  obtain ⟨F,hz,hF,hi,hs⟩ := shear_zero (roots h)
  have hn : 0<h := by omega
  have hu : Phase.UnitSet (roots h) := fun _ hx => roots_unit hn hx
  have hr := OneLayer.of_dense hn (Subset.refl (roots h)) (by rw [card_roots hn];omega)
  refine ⟨_,F,⟨hu.general.image_affine F,hs⟩,?_,?_,rfl,hi,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    rw [←hF]
    apply mem_image_of_mem
    rwa [mem_roots hn,he.neg_pow,←mem_roots hn]
  · intro h₁
    obtain ⟨x,hx,hf⟩ := mem_image.mp h₁
    exact unit_ne (hu x hx) (F.injective (hf.trans hz.symm))
  · rw [card_image_of_injective _ F.injective,card_roots hn]
  rw [card_lines_affine,card_lines,hr.card hn]

end Local

end Wiring

end Directions
