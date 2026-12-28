module

public import Directions.Occupancy.Twin
public import Directions.Occupancy.ConvexTriangle

/-!
# Counting interior points

We use the ambient real interior and record the relation between
the count and the size of a convex subset in general position.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical

def innerPoints (P : Finset ℂ) : Finset ℂ :=
  P.filter fun x => x ∈ interior (convexHull ℝ (P : Set ℂ))

variable {h n C : ℕ} {p x y : ℂ} {P V : Finset ℂ}

theorem mem_inner : x ∈ innerPoints P ↔ x ∈ P ∧ x ∈ interior (convexHull ℝ (P : Set ℂ)) :=
  mem_filter

theorem inner_not_vertex (hx : x ∈ innerPoints P) : ¬Vertex P x :=
  fun hv => Set.disjoint_left.mp (disjoint_interior_extremePoints _) (mem_inner.mp hx).2 hv

theorem inner_image (F : PlaneMap) (P : Finset ℂ) :
    innerPoints (P.image F) = (innerPoints P).image F := by
  ext x
  rw [mem_inner,←affine_interior_hull]
  constructor
  · rintro ⟨hx,y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_inner.mpr ⟨F.injective he ▸ hz,hy⟩)
  intro h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨hm,hi⟩ := mem_inner.mp hy
  exact ⟨mem_image_of_mem _ hm,Set.mem_image_of_mem _ hi⟩

theorem card_inner_image (F : PlaneMap) (P : Finset ℂ) :
    (innerPoints (P.image F)).card = (innerPoints P).card := by
  rw [inner_image,card_image_of_injective _ F.injective]

theorem inner_at_most_one (he : EllipseOrCentre P) : (innerPoints P).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hne
  exact inner_not_vertex hy ((he.nonvertex (mem_inner.mp hx).1 (inner_not_vertex hx)).2 y
    (mem_inner.mp hy).1 (Ne.symm hne))

theorem General.convex_part (hg : General P) (hn : 3 ≤ P.card) :
    ∃ V ⊆ P, (∀ x ∈ V, Vertex V x) ∧ V.card + (innerPoints P).card = P.card := by
  have hs : innerPoints P ⊆ P := filter_subset ..
  refine ⟨_, sdiff_subset (s := P) (t := innerPoints P),?_,card_sdiff_add_card_eq_card hs⟩
  intro x hx
  obtain ⟨hx',hnx⟩ := mem_sdiff.mp hx
  exact (hg.vertex_of_not_interior hx' (fun h => hnx (mem_inner.mpr ⟨hx',h⟩))
    (hg.hull_interior hn)).of_subset sdiff_subset hx

theorem multiple_twin (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hm : (lines P).card + 5 ≤ 2*P.card) (hk : 2 ≤ (innerPoints P).card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    ∃ (F : PlaneMap) (h : ℕ) (p : ℂ), P.image F = Twin.config h p ∧ Twin.Valid h p :=
  (disc_or_twin hc hn hg hm hs hv ha).resolve_left (fun he => by
    have := inner_at_most_one he; omega)

theorem multiple_gap (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hk : 2 ≤ (innerPoints P).card) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (ha : P.card ≤ C * V.card) :
    ((lines P).card+6 = 2*P.card ∧ Even P.card) ∨ 2*P.card ≤ (lines P).card+4 := by
  by_cases hm : (lines P).card + 5 ≤ 2*P.card
  · obtain ⟨F,h,p,he,v⟩ := multiple_twin hc hn hg hm hk hs hv ha
    have h1 := v.direction_count
    have h2 := v.card
    rw [←he,card_lines_affine,card_image_of_injective _ F.injective] at h1
    rw [←he,card_image_of_injective _ F.injective] at h2
    exact Or.inl ⟨h1,by rw [h2];exact v.even.add (by decide)⟩
  omega

theorem seven_two : sevenThreshold 2 ≤ 10^15 := by decide +kernel

theorem half_convex (hg : General P) (hn : 3 ≤ P.card) (ha : 2*(innerPoints P).card ≤ P.card) :
    ∃ V ⊆ P, (∀ x ∈ V, Vertex V x) ∧ P.card ≤ 2 * V.card := by
  obtain ⟨V,hs,hv,h⟩ := hg.convex_part hn
  exact ⟨V,hs,hv,by omega⟩

end Directions
