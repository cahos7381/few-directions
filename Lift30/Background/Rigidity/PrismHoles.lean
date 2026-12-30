module

public import Lift30.Background.Results.JamisonRuns

/-!
# Two missing labels on a polygon occupied strictly beyond half
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}

def absent (S : Finset ℂ) (N : ℕ) := roots N \ products S

structure Border (S : Finset ℂ) (N : ℕ) : Prop where
  large : 2<N
  sub : S⊆roots N
  size : 2*S.card=N+2
  count : (lines S).card+2=N

theorem div_root (hp : 0<N) (hx : x∈roots N) (hy : y∈roots N) : x/y∈roots N := by
  rw [div_eq_mul_inv]
  exact mul_mem_roots hp hx (inv_mem_roots hp hy)

theorem product_in (hp : 0<N) (hs : S⊆roots N) : products S⊆roots N := by
  have hu : UnitSet S := fun _ hx => roots_unit hp (hs hx)
  intro z hz
  obtain ⟨x,hx,y,hy,-,rfl⟩ := (mem_products hu).mp hz
  exact mul_mem_roots hp (hs hx) (hs hy)

theorem gap_size (hp : 0<N) (hs : S⊆roots N) :
    (absent S N).card+(lines S).card=N := by
  have he := card_sdiff_add_card_eq_card (product_in hp hs)
  rw [card_lines]
  rwa [prod_card,card_roots hp] at he

theorem ordinary (hp : 0<N) (hs : S⊆roots N) (hc : N<2*S.card) : S*S=roots N := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    exact mul_mem_roots hp (hs ha) (hs hb)
  intro z hz
  have hn := unit_ne (roots_unit hp hz)
  let V := S.image (z/·)
  have hv : V⊆roots N := image_subset_iff.mpr fun _ hx => div_root hp hz (hs hx)
  have hw : V.card=S.card := card_image_of_injective _ (fun x y he =>
    inv_injective (mul_left_cancel₀ hn (by simpa only [div_eq_mul_inv] using he)))
  have hd : ¬Disjoint S V := by
    intro h
    have ht := card_le_card (union_subset hs hv)
    rw [card_union_of_disjoint h,hw,card_roots hp] at ht
    omega
  obtain ⟨x,hx,hv'⟩ := not_disjoint_iff.mp hd
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv'
  exact mem_mul.mpr ⟨_,hx,_,hy,div_mul_cancel₀ _ (unit_ne (roots_unit hp (hs hy)))⟩

namespace Border
variable (e : Border S N)
include e

theorem pos : 0<N := by have := e.large;omega

theorem even : Even N := ⟨S.card-1,by have := e.size;omega⟩

theorem unit : UnitSet S := fun _ hx => roots_unit e.pos (e.sub hx)

theorem two : (absent S N).card=2 := by
  have := gap_size e.pos e.sub
  have := e.count
  omega

theorem full : S*S=roots N := ordinary e.pos e.sub (by have := e.size;omega)

theorem equal (hx : x∈S) (hy : y∈S) (hz : x*y∈absent S N) : x=y := by
  by_contra h
  exact (mem_sdiff.mp hz).2 ((mem_products e.unit).mpr ⟨_,hx,_,hy,h,rfl⟩)

theorem owner (ha : a∈absent S N) : ∃ x∈S, x*x=a := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (e.full.symm.subset (mem_sdiff.mp ha).1)
  obtain rfl := e.equal hx hy ha
  exact ⟨_,hx,rfl⟩

end Border

end Turn.Rim

end Directions
