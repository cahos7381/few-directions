/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgBox
public import Toric31.Growth.CGShapeTorsion
public import Profile31.Levels.LevelClear

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite support after adjoining the algebraic multiplier. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

open Algebraic IntermediateField

/-- Phase-dependent translations may share the same rational basis over the algebraic axis. -/
structure Shift (u : ℂ) (f : ℕ) (v : Fin r → ℂ) (w : ℕ) where
  basis : Fin w → ℂ
  support : Finset ℂ
  R : ℕ
  pos : 2≤R
  letter : ∀ p∈support,∃ i : Fin w,∃ j<R,p=u^j*basis i
  word : ∀ i : Fin r,∀ z∈phases f,Word support (z*v i) R

theorem shifted (v : Fin r → ℂ) (b : Fin w → ℂ)
    (h : ∀ i : Fin r,∀ z∈phases f,z*v i ∈ Submodule.span ℚ⟮u⟯ (Set.range b)) :
    Nonempty (Shift u f v w) := by
  let X : Finset ℂ := (univ ×ˢ phases f).image fun t => t.2*v t.1
  have hX : ∀ x∈X,x∈Submodule.span ℚ⟮u⟯ (Set.range b) := by
    intro x hx
    obtain ⟨⟨i,z⟩,ht,rfl⟩ := mem_image.mp hx
    exact h i z (mem_product.mp ht).2
  obtain ⟨b',hb⟩ := Levels.lattice_cover hX
  let U : Finset Chart := X.image (fun x => ((1:ℂ),x))
  have hU : ∀ g∈U,g.2∈Submodule.span ℤ (Two.letters u b') := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact hb x hx
  obtain ⟨A⟩ := Two.data b' hU
  refine ⟨⟨b',A.P,A.C,A.hc,A.letter,fun i z hz => ?_⟩⟩
  have hm : z*v i∈X := mem_image.mpr ⟨(i,z),mem_product.mpr ⟨mem_univ _,hz⟩,rfl⟩
  exact A.words _ (mem_image_of_mem (fun x => ((1:ℂ),x)) hm)

theorem word_step {Y : Finset ℂ} (hw : Word T y c)
    (hTs : ∀ t∈T,Step Y (Y.card/(c*h)) (a*t)) (hh : 0<h) :
    Step Y (Y.card/h) (a*y) := by
  have hm : Moves Y (Y.card/(c*h)) (T.image (a*·)) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact hTs t ht
  have hs := (Two.scale_word hw a).shift hm
  refine ⟨hs.1,hs.2.trans ((Nat.le_div_iff_mul_le hh).mpr ?_)⟩
  rw [mul_right_comm]
  exact Nat.mul_div_le ..

end MixedMahler

end ComplexGap

end Directions.Critical
