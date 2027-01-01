/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.CGCyclicLevels

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The total multiplicative cost is shared by the whole affine family. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open Fill Two

variable {q x u t : ℂ} {V U A B : Finset ℂ} {d n H : ℕ}
  {S : Finset Chart} {z : Chart} {v : Fin d → ℂ}

def targets (S : Finset Chart) (V : Finset ℂ) : Finset Chart :=
  (S ×ˢ V).image fun p => (1,p.1.2/(p.1.1*p.2))

theorem targets_data (v : Fin d → ℂ)
    (ht : ∀ z∈S,∀ t∈V,z.2/(z.1*t)∈Submodule.span ℤ (letters q v)) :
    Nonempty (Data (targets S V) q v) := by
  apply data
  intro w hw
  obtain ⟨⟨z,t⟩,hp,rfl⟩ := mem_image.mp hw
  exact ht _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

theorem targets_left (S : Finset Chart) (V : Finset ℂ) (q : ℂ) :
    Left (targets S V) q := by
  intro w hw
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  exact Or.inl rfl

def Safe (S : Finset Chart) (q : ℂ) (n H : ℕ) (B : Finset ℂ) : Prop :=
  n * edge (q*·) B ≤ B.card ∧ H * (residual S B q).card ≤ S.card*B.card

theorem Safe.union (ha : Safe S q n H A) (hb : Safe S q n H B)
    (hd : Disjoint A B) : Safe S q n H (A∪B) := by
  have hs : residual S (A∪B) q ⊆ residual S A q ∪ residual S B q := by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hy
    have hh {X : Finset ℂ} (hx : X⊆A∪B) (hp : y∈X.image (act z)) :
        y∈residual S X q :=
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,hz,hp⟩,
        fun h => hn (union_subset_union hx (image_subset_image hx) h)⟩
    rw [image_union] at hw
    exact mem_union.mpr ((mem_union.mp hw).imp (hh subset_union_left) (hh subset_union_right))
  constructor
  · rw [card_union_of_disjoint hd]
    apply (Nat.mul_le_mul_left n (edge_union _ _ _)).trans
    rw [mul_add]
    exact Nat.add_le_add ha.1 hb.1
  apply (Nat.mul_le_mul_left H ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [mul_add,card_union_of_disjoint hd,mul_add]
  exact Nat.add_le_add ha.2 hb.2

variable (D : Data (targets S V) q v) (T : Start S q V)

include T in
theorem shift_bound (hz : z∈S) (hu : u∈levels q V n) (hH : 1≤H) :
    H * ((D.seed n H).image (·+z.2/(z.1*u)) \ D.seed n H).card ≤ (D.seed n H).card := by
  obtain ⟨j,hj,t,ht,rfl⟩ := mem_levels.mp hu
  have hw : (1,z.2/(z.1*t)) ∈ targets S V :=
    mem_image.mpr ⟨(z,t),mem_product.mpr ⟨hz,ht⟩,rfl⟩
  have hb := D.inner T.nz (targets_left S V q) hw hH
    (show (q^j)⁻¹∈AnyFill.levels q n from mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)
  have he : z.2/(z.1*(t/q^j)) = 1*(Two.shift (1,z.2/(z.1*t))).2/(q^j)⁻¹ := by
    simp [Two.shift,div_eq_mul_inv]
    ring
  rw [he]
  exact hb

theorem in_container (hu : u∈U∪U.image (q*·)) (hy : t∈B) :
    u*(x+t) ∈ tile U B x ∪ (tile U B x).image (q*·) := by
  rcases mem_union.mp hu with h | h
  · exact mem_union_left _ (mem_tile.mpr ⟨u,h,t,hy,rfl⟩)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  rw [mul_assoc]
  exact mem_union_right _ (mem_image_of_mem _ (mem_tile.mpr ⟨w,hw,t,hy,rfl⟩))

include T in
theorem tile_safe (x : ℂ) (hH : 1≤H)
    (he : (tile (levels q V n) (D.seed n H) x).card =
      (levels q V n).card*(D.seed n H).card) :
    Safe S q n H (tile (levels q V n) (D.seed n H) x) := by
  let U := levels q V n
  let B := D.seed n H
  let X := tile U B x
  let W := X ∪ X.image (q*·)
  constructor
  · rw [tile_levels]
    exact dilation T.nz _ _ _
  rw [he]
  apply Easy.excess_union S (fun z => X.image (act z)) W
  intro z hz
  let F := fun u => B.image (fun y => act z (u*(x+y)))
  have hs : X.image (act z) ⊆ U.biUnion F := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_tile.mp hw
    exact mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hy⟩
  apply (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff hs (Subset.refl W)))).trans
  apply Easy.excess_union U F W
  intro u hu
  have hv := T.advance hz hu
  have hn := T.advance_ne hz hu
  have hsub : F u \ W ⊆
      (B.image (·+z.2/(z.1*u)) \ B).image (fun y => z.1*u*(x+y)) := by
    intro t ht
    obtain ⟨ht,hw⟩ := mem_sdiff.mp ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have hact : z.1*u*(x+(y+z.2/(z.1*u)))=act z (u*(x+y)) := by
      rw [←add_assoc,mul_add,mul_div_cancel₀ _ hn,mul_assoc]
      rfl
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hy,?_⟩,hact⟩
    intro hh
    apply hw
    rw [←hact]
    exact in_container hv hh
  exact (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)).trans
    (shift_bound D T hz hu hH)

end Cyclic

end ComplexGap

end Directions.Critical
