/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Upper.CGTwoJoint

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Distinct cyclic levels with finitely many initial multipliers. -/

namespace ComplexGap

namespace Cyclic

open scoped Topology

open Fill

variable {V U B : Finset ℂ} {q t x u : ℂ} {n : ℕ} {S : Finset Chart} {z : Chart}

/-- A finite set of starting multipliers which can advance by at most one step. -/
structure Start (S : Finset Chart) (q : ℂ) (V : Finset ℂ) : Prop where
  nz : q≠0
  nonempty : V.Nonempty
  each : ∀ t∈V,t≠0
  step : ∀ z∈S,∀ t∈V,z.1*t∈V∪V.image (q*·)

def levels (q : ℂ) (V : Finset ℂ) (n : ℕ) :=
  (range n ×ˢ V).image fun p => p.2/q^p.1

theorem mem_levels : u∈levels q V n ↔ ∃ j<n, ∃ t∈V, t/q^j=u := by
  simp [levels,and_assoc,exists_and_left]

theorem card_levels (q : ℂ) (V : Finset ℂ) (n : ℕ) :
    (levels q V n).card ≤ n*V.card :=
  card_image_le.trans (by rw [card_product,card_range])

theorem Start.nonempty_levels (T : Start S q V) (hn : 1≤n) : (levels q V n).Nonempty := by
  obtain ⟨t,ht⟩ := T.nonempty
  exact ⟨_,mem_levels.mpr ⟨0,hn,t,ht,rfl⟩⟩

theorem Start.nonzero (T : Start S q V) (hu : u∈levels q V n) : u≠0 := by
  obtain ⟨j,_,t,ht,rfl⟩ := mem_levels.mp hu
  exact div_ne_zero (T.each _ ht) (pow_ne_zero _ T.nz)

theorem Start.advance (T : Start S q V) (hz : z∈S) (hu : u∈levels q V n) :
    z.1*u∈levels q V n ∪ (levels q V n).image (q*·) := by
  obtain ⟨j,hj,t,ht,rfl⟩ := mem_levels.mp hu
  rw [←mul_div_assoc]
  rcases mem_union.mp (T.step z hz t ht) with h | h
  · exact mem_union_left _ (mem_levels.mpr ⟨j,hj,_,h,rfl⟩)
  obtain ⟨w,hw,he⟩ := mem_image.mp h
  rw [←he,mul_div_assoc]
  exact mem_union_right _ (mem_image_of_mem _ (mem_levels.mpr ⟨j,hj,w,hw,rfl⟩))

theorem Start.advance_ne (T : Start S q V) (hz : z∈S) (hu : u∈levels q V n) :
    z.1*u≠0 := by
  rcases mem_union.mp (T.advance hz hu) with h | h
  · exact T.nonzero h
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  rw [←he]
  exact mul_ne_zero T.nz (T.nonzero hv)

def tile (U B : Finset ℂ) (x : ℂ) := (U ×ˢ B).image fun p => p.1*(x+p.2)

theorem mem_tile : t∈tile U B x ↔ ∃ u∈U, ∃ y∈B, u*(x+y)=t := by
  simp [tile,and_assoc,exists_and_left]

theorem fresh (hu : ∀ u∈U,u≠0) (hb : 0∈B) (A : Finset ℂ) :
    ∃ x, Disjoint (tile U B x) A ∧ (tile U B x).card=U.card*B.card := by
  have hu' : ∀ u∈insert 1 U,u≠0 := by
    intro u h
    rcases mem_insert.mp h with rfl | h
    · exact one_ne_zero
    exact hu _ h
  let X : Algebraic.Block ∅ 1 :=
    ⟨insert 1 U,B,1,one_ne_zero,mem_insert_self ..,hb,hu',by simp,by simp⟩
  obtain ⟨x,hd,hx⟩ := X.fresh A
  have hs : U ×ˢ B ⊆ insert 1 U ×ˢ B :=
    product_subset_product (subset_insert ..) (Subset.refl _)
  have he : X.copy x=tile (insert 1 U) B x := by
    simp [X,Algebraic.Block.copy,Algebraic.Block.draw,tile]
  rw [he] at hd hx
  refine ⟨x,hd.mono_left (image_subset_image hs),?_⟩
  change (tile (insert 1 U) B x).card=(insert 1 U).card*B.card at hx
  unfold tile at hx ⊢
  rw [←card_product,card_image_iff] at hx ⊢
  exact hx.mono (coe_subset.mpr hs)

theorem tile_levels (q : ℂ) (V B : Finset ℂ) (n : ℕ) (x : ℂ) :
    tile (levels q V n) B x = block q (tile V B x) n 0 := by
  ext t
  rw [mem_tile,mem_block]
  constructor
  · rintro ⟨u,hu,y,hy,rfl⟩
    obtain ⟨j,hj,v,hv,rfl⟩ := mem_levels.mp hu
    exact ⟨j,hj,_,mem_tile.mpr ⟨v,hv,y,hy,rfl⟩,by rw [add_zero,div_mul_eq_mul_div]⟩
  rintro ⟨j,hj,w,hw,rfl⟩
  obtain ⟨v,hv,y,hy,rfl⟩ := mem_tile.mp hw
  exact ⟨_,mem_levels.mpr ⟨j,hj,v,hv,rfl⟩,y,hy,by rw [add_zero,div_mul_eq_mul_div]⟩

end Cyclic

end ComplexGap

end Directions.Critical
