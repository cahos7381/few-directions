module

public import Directions.NearMinimum.WireGrid

/-!
# Six points at a good start are on one conic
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

structure Tied (P : Finset ℂ) (s : ℕ) (p : ℂ) (X : Finset ℂ) : Prop where
  full : Full P X
  root : p∈X
  holds : ∀ i<5, across P s p (i+1)∈X

theorem different_sides (hg : General P) (h : (Tri.mk x y z).Proper P) (w : ℂ) :
    sides ⟨x,y,z⟩≠sides ⟨y,z,w⟩ := by
  intro hs
  obtain ⟨hx,hy,hz,hxy,hxz,hyz⟩ := h
  have hr : ray (y-x)=ray (z-y) := congrArg Prod.fst hs
  rw [ray_swap z y hyz.symm] at hr
  exact hxz (same_point hg hy hx hz hxy hyz.symm hr)

theorem Good.tri (h : Good P s p) (hj : j≤1) :
    (Tri.mk (along P s p j) (along P s p (j+1)) (along P s p (j+2))).Proper P := by
  refine ⟨(h.rows j (by omega)).mem,(h.rows (j+1) (by omega)).mem,
    (h.rows (j+2) (by omega)).mem,?_,?_,?_⟩
  all_goals intro he;have := h.separate (by omega) (by omega) he;omega

namespace Regular
variable (hP : Regular P)
include hP

theorem shifted (h : Good P s p) (hi : i<5) (hj : j<3) :
    det (across P s p (i+1)-along P s p j) (across P s p i-along P s p (j+1))=0 := by
  apply hP.parallel (hP.array h (i:=i+1) (j:=j) (by omega) (by omega))
  rw [show i+1+j=i+(j+1) by omega]
  exact hP.array h (by omega) (by omega)

theorem local_conic (h : Good P s p) : ∃ X, Tied P s p X := by
  let T := Tri.mk (along P s p 0) (along P s p 1) (along P s p 2)
  let T' := Tri.mk (along P s p 1) (along P s p 2) (along P s p 3)
  have ht : T.Proper P := h.tri (j:=0) (by decide)
  have ht' : T'.Proper P := h.tri (j:=1) le_rfl
  let M := (range 5).image fun i => across P s p (i+1)
  have hm : M⊆P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (h.columns _ (by have := mem_range.mp hi;omega)).mem
  have hs : OnConic (T.pts∪M) := by
    apply matches_conic hP.gen ht ht' (different_sides hP.gen ht _)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp hi
    exact ⟨across P s p i,hP.shifted h hi (j:=0) (by decide),
      hP.shifted h hi (j:=1) (by decide),hP.shifted h hi (j:=2) (by decide)⟩
  obtain ⟨X,hx,hl⟩ := Observers.extend (union_subset (Tri.mem ht) hm) hs
  refine ⟨X,hx,hl (mem_union_left _ ?_),fun i hi =>
    hl (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))⟩
  simp [Tri.pts,T,along_zero hP]

end Regular

end Wiring

end Directions
