module

public import Lift30.Background.Rigidity.IsleBeyond

/-!
# Integer coordinates for rotations and reflections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
open Symmetry

def grid (g : ℂ) (A : Finset ℕ) := A.image (g^·)
def read (N w : ℕ) := (range N).filter fun i => w.testBit i
def plus (N j i : ℕ) := (j+i)%N
def minus (N j i : ℕ) := (j+N-i)%N

theorem subset (hp : 0<N) (hg : IsPrimitiveRoot g N) (A : Finset ℕ) :
    grid g A⊆roots N := image_subset_iff.mpr (fun i _ => power_root hp hg.pow_eq_one i)

theorem size (hg : IsPrimitiveRoot g N) (h : A⊆range N) : (grid g A).card=A.card :=
  card_image_of_injOn (fun _ hi _ hj => hg.pow_inj (mem_range.mp (h hi)) (mem_range.mp (h hj)))

theorem inject (hg : IsPrimitiveRoot g N) (ha : A⊆range N) (hb : B⊆range N)
    (he : grid g A=grid g B) : A=B := by
  have hi : Set.InjOn (g^·) (↑(range N)) := fun _ hi _ hj =>
    hg.pow_inj (mem_range.mp hi) (mem_range.mp hj)
  apply coe_injective
  apply (hi.image_eq_image_iff ha hb).mp
  rw [←coe_image,←coe_image]
  exact congrArg (fun S : Finset ℂ => (↑S : Set ℂ)) he

theorem read_eq (hA : A⊆range N) (hw : Represents w A) : read N w=A := by
  ext i
  rw [read,mem_filter,hw]
  exact and_iff_right_of_imp (fun hi => hA hi)

theorem spin (hp : 0<N) (hg : IsPrimitiveRoot g N) (A : Finset ℕ) (j : ℕ) :
    (grid g A).image (rotation (g^j))=grid g (A.image (plus N j)) := by
  rw [grid,grid,image_image,image_image]
  refine image_congr fun i _ => ?_
  simp only [Function.comp_apply,rotation_apply (pow_ne_zero _ (hg.ne_zero hp.ne')),
    ←pow_add,plus,hg.eq_orderOf,pow_mod_orderOf]

theorem mirror (hp : 0<N) (hg : IsPrimitiveRoot g N) (ha : A⊆range N) (j : ℕ) :
    (grid g A).image (reflection (g^j))=grid g (A.image (minus N j)) := by
  have hu : UnitSet (grid g A) := fun _ hx => roots_unit hp (subset hp hg A hx)
  rw [←shift_reflect hu (pow_ne_zero _ (hg.ne_zero hp.ne')),grid,grid,
    shift,Finset.inv_def,image_image,image_image,image_image]
  refine image_congr fun i hi => ?_
  have ht := mem_range.mp (ha hi)
  have he : g^(j+N-i)=g^j*(g^i)⁻¹ := by
    rw [pow_sub₀ _ (hg.ne_zero hp.ne') (by omega),pow_add,hg.pow_eq_one,mul_one]
  simp only [Function.comp_apply,minus,←he,hg.eq_orderOf,pow_mod_orderOf]

end Turn.Isle

end Directions
