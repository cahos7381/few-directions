module

public import Directions.Occupancy.Interiors

/-!
# Interior points of a regular polygon enlarged by opposite poles

Exactly two opposite open arcs are hidden. Their endpoints
and both poles remain on the supporting lines.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Twin

open Chord

variable {h : ℕ} {p x y : ℂ}

def arc (h : ℕ) (p : ℂ) := (roots h).filter (fun x => 1 < (x*conj p).re)

theorem mem_arc : x ∈ arc h p ↔ x ∈ roots h ∧ 1 < (x*conj p).re := mem_filter

theorem arcs_disjoint (h : ℕ) (p : ℂ) : Disjoint (arc h p) (arc h (-p)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have h₁ := (mem_arc.mp hx).2
  have h₂ := (mem_arc.mp hy).2
  rw [map_neg,mul_neg,neg_re] at h₂
  linarith

namespace Valid

theorem opposite (v : Valid h p) : Valid h (-p) := by
  have he : config h (-p) = config h p := by rw [config,config,neg_neg,insert_comm]
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  exact ⟨v.size,v.even,by rw [norm_neg];exact v.off,he.symm ▸ v.general,
    -t,v.neg ht,-u,v.neg hu,neg_inj.not.mpr hn,ht'.neg,hu'.neg⟩

theorem arc_card (v : Valid h p) : (arc h (-p)).card = (arc h p).card := by
  have he : arc h (-p) = (arc h p).image (-·) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hh⟩ := mem_arc.mp hx
      refine mem_image.mpr ⟨-x,mem_arc.mpr ⟨v.neg hx,?_⟩,neg_neg _⟩
      rwa [map_neg,mul_neg,←neg_mul] at hh
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hh⟩ := mem_arc.mp hy
    exact mem_arc.mpr ⟨v.neg hy,by rwa [map_neg,neg_mul_neg]⟩
  rw [he,card_image_of_injective _ neg_injective]

theorem hidden (v : Valid h p) (hx : x ∈ arc h p) : x ∈ innerPoints (config h p) := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := v.contacts
  obtain ⟨hx,hh⟩ := mem_arc.mp hx
  refine mem_inner.mpr ⟨sub hx,?_⟩
  by_contra h
  exact behind ht' hu' hn (roots_unit v.pos ht) (roots_unit v.pos hu) (roots_unit v.pos hx)
    v.off hh pos_mem (sub ht) (sub hu) (v.general.vertex_of_not_interior (sub hx) h
      (v.general.hull_interior (by rw [v.card];have := v.size;omega)))

theorem pole_visible (v : Valid h p) : Vertex (config h p) p := by
  refine furthest v.general pos_mem v.nz ?_
  intro y hy
  rcases mem.mp hy with rfl|rfl|hy
  · exact (norm_neg _).le
  · exact le_rfl
  rw [roots_unit v.pos hy]
  exact v.outside.le

theorem inner_eq (v : Valid h p) : innerPoints (config h p) = arc h p ∪ arc h (-p) := by
  have he : config h (-p) = config h p := by rw [config,config,neg_neg,insert_comm]
  apply Subset.antisymm
  · intro x hx
    have hn := inner_not_vertex hx
    rcases mem.mp (mem_inner.mp hx).1 with rfl|rfl|hr
    · exact (hn (he ▸ v.opposite.pole_visible)).elim
    · exact (hn v.pole_visible).elim
    have hu := roots_unit v.pos hr
    by_contra hh
    have h₁ : (x*conj p).re ≤ 1 :=
      le_of_not_gt (fun h => hh (mem_union_left _ (mem_arc.mpr ⟨hr,h⟩)))
    have h₂ : (x*conj (-p)).re ≤ 1 :=
      le_of_not_gt (fun h => hh (mem_union_right _ (mem_arc.mpr ⟨hr,h⟩)))
    apply hn (vertex_axis v.general (sub hr) (unit_ne hu) ?_)
    intro y hy
    rw [unit_conj hu,one_re]
    rcases mem.mp hy with rfl|rfl|hy
    · rwa [proj_swap]
    · rwa [proj_swap]
    exact (abs_le.mp (abs_re_le_norm (y*conj x))).2.trans_eq
      (by rw [norm_mul,norm_conj,hu,roots_unit v.pos hy,one_mul])
  apply union_subset (fun _ hx => v.hidden hx)
  rw [←he]
  exact fun _ hx => v.opposite.hidden hx

theorem inner_card (v : Valid h p) : (innerPoints (config h p)).card = 2*(arc h p).card := by
  rw [v.inner_eq,card_union_of_disjoint (arcs_disjoint ..),v.arc_card,two_mul]

end Valid

end Twin

end Directions
