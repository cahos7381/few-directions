module

public import Directions.NearMinimum.RecoverAngle

/-!
# Counting non-diametral secants after one restoration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Hidden

open Chord Solo Twin

variable {P B C : Finset ℂ} {p t u x y c : ℂ} {h r : ℕ}

theorem Restored.nonaxial (a : Restored P B p h)
    (hy : y ∈ B) (ht : Through p x y) : x ≠ -y := by
  rintro rfl'
  rw [rfl',Through] at ht
  apply a.axis_free hy
  linear_combination -ht

theorem Restored.charge_bound (a : Restored P B p h) (e : External h p)
    (hs : C ⊆ roots h \ B) (hc : ∀ x ∈ C, ∃ y ∈ B, Through p x y) :
    C.card ≤ (lateral h p).card := by
  let L := lateral h p
  let D := L ∩ C
  have hd : D ⊆ L := inter_subset_left
  have hsub : C ⊆ D ∪ (L \ D).image (partner p) := by
    intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp (hs hx)
    obtain ⟨y,hy,ht⟩ := hc _ hx
    have hy' := a.poly.sub hy
    have hne : x ≠ y := fun e => hn (e.symm ▸ hy)
    have hop := a.nonaxial hy ht
    rcases e.orient hx' hy' hne ht with h|h
    · apply mem_union_left
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨h,?_⟩,hx⟩
      rw [ht.partner_eq (roots_unit e.pos hx') e.off]
      exact fun e => hop (by rw [e,neg_neg])
    apply mem_union_right
    have he := ht.swap.partner_eq (roots_unit e.pos hy') e.off
    refine mem_image.mpr ⟨y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,by rwa [he]⟩,?_⟩,he⟩
    exact fun h' => (mem_sdiff.mp (hs (mem_inter.mp h').2)).2 hy
  have hle := (card_le_card hsub).trans (card_union_le ..)
  have hi := card_image_le (s := L \ D) (f := partner p)
  have hh := card_sdiff_add_card_eq_card hd
  change C.card ≤ L.card
  omega

/-- A rotation carrying the two contacts to the canonical pair. -/
structure Angle (h : ℕ) (p : ℂ) (r : ℕ) (c : ℂ) : Prop where
  short : Short h r
  root : c ∈ roots h
  eq : c*p = pole h r

theorem angle (hh : 0 < h) (ht : t ∈ roots h) (hu : u ∈ roots h)
    (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    ∃ r c, Angle h p r c := by
  obtain ⟨r,a,x,hx,h₁,h₂⟩ := ordered_contacts hh ht hu hn ht' hu'
  have hx0 := unit_ne (roots_unit hh hx)
  exact ⟨r,x⁻¹,a,inv_mem_roots hh hx,by rw [pole_identified a hx0 h₁ h₂,inv_mul_cancel_left₀ hx0]⟩

namespace Angle

theorem unit (a : Angle h p r c) : ‖c‖ = 1 := roots_unit a.short.pos a.root

theorem external (a : Angle h p r c) : External h p := by
  have hp := a.short.radius
  rw [←a.eq,norm_mul,a.unit,one_mul] at hp
  exact ⟨a.short.pos,hp⟩

theorem proj (a : Angle h p r c) (x : ℂ) :
    (c*x*conj (pole h r)).re = (x*conj p).re := by
  rw [←a.eq,map_mul,show c*x*(conj c*conj p) = (c*conj c)*(x*conj p) by ring,
    unit_conj a.unit,one_mul]

theorem side (a : Angle h p r c) (hx : x ∈ lateral h p) :
    c*x ∈ lateral h (pole h r) := by
  obtain ⟨hh,hn⟩ := mem_filter.mp hx
  obtain ⟨hx',hs,hy⟩ := mem_heads.mp hh
  have hc := rotate_through a.unit (through_partner (roots_unit a.short.pos hx') a.external.off)
  rw [a.eq] at hc
  have hx₁ := mul_mem_roots a.short.pos a.root hx'
  have he := hc.partner_eq (roots_unit a.short.pos hx₁) a.short.external.off
  refine mem_filter.mpr ⟨mem_heads.mpr ⟨hx₁,by rwa [a.proj],by rw [he];exact mul_mem_roots a.short.pos a.root hy⟩,?_⟩
  rw [he,←mul_neg]
  exact (mul_right_injective₀ (unit_ne a.unit)).ne hn

theorem bound (a : Angle h p r c) :
    (lateral h p).card ≤ if h = 4*r ∧ 3 ∣ h then 2 else 0 := by
  rw [←a.short.lateral_card,←card_image_of_injective (lateral h p)
    (mul_right_injective₀ (unit_ne a.unit))]
  exact card_le_card (image_subset_iff.mpr (fun _ hx => a.side hx))

end Angle


theorem Restored.count (a : Restored P B p h) :
    ∃ r c, Angle h p r c ∧ h ≤ B.card+1+(if h = 4*r ∧ 3 ∣ h then 2 else 0) := by
  obtain ⟨⟨t,ht,u,hu,hn,ht',hu'⟩,C,hc,hch,hs⟩ := a.packet
  obtain ⟨r,c,w⟩ := angle a.pos ht hu hn ht' hu'
  exact ⟨r,c,w,by have := (a.charge_bound w.external hc hch).trans w.bound;omega⟩

theorem Angle.arc_le (a : Angle h p r c) : (arc h p).card ≤ r-1 := by
  rw [← a.short.pieces,← card_image_of_injective (arc h p) (mul_right_injective₀ (unit_ne a.unit))]
  apply card_le_card
  apply image_subset_iff.mpr
  intro x hx
  obtain ⟨hx,hh⟩ := mem_arc.mp hx
  exact mem_arc.mpr ⟨mul_mem_roots a.short.pos a.root hx,by rwa [a.proj]⟩

theorem inner_sub (a : External h p) (hg : General P) (hs : P ⊆ Twin.config h p) :
    innerPoints P ⊆ arc h p ∪ arc h (-p) := by
  have hmax (x) (hx : x ∈ P) : ‖x‖ ≤ ‖p‖ := by
    rcases Twin.mem.mp (hs hx) with rfl|rfl|h
    · exact (norm_neg _).le
    · exact le_rfl
    exact (roots_unit a.pos h).le.trans a.outside.le
  intro x hx
  have hn := inner_not_vertex hx
  have hm := (mem_inner.mp hx).1
  rcases Twin.mem.mp (hs hm) with rfl|rfl|hr
  · exact (hn (furthest hg hm (neg_ne_zero.mpr a.nz) (by simpa using hmax))).elim
  · exact (hn (furthest hg hm a.nz hmax)).elim
  have hu := roots_unit a.pos hr
  by_contra h
  have h₁ : (x*conj p).re ≤ 1 :=
    le_of_not_gt (fun d => h (mem_union_left _ (mem_arc.mpr ⟨hr,d⟩)))
  have h₂ : (x*conj (-p)).re ≤ 1 :=
    le_of_not_gt (fun d => h (mem_union_right _ (mem_arc.mpr ⟨hr,d⟩)))
  apply hn (vertex_axis hg hm (unit_ne hu) ?_)
  intro y hy
  rw [unit_conj hu,one_re]
  rcases Twin.mem.mp (hs hy) with rfl|rfl|hy
  · rwa [proj_swap]
  · rwa [proj_swap]
  exact Moving.dot_le (roots_unit a.pos hy) hu

theorem Angle.inner_le (a : Angle h p r c) (hg : General P) (hs : P ⊆ Twin.config h p)
    (he : Even h) : (innerPoints P).card ≤ 2*(r-1) := by
  have hn : (arc h (-p)).card = (arc h p).card := by
    change (Moving.cap (roots h) (-p)).card = (Moving.cap (roots h) p).card
    rw [Moving.neg_cap a.short.pos he,card_image_of_injective _ neg_injective]
  have h := (card_le_card (inner_sub a.external hg hs)).trans (card_union_le ..)
  rw [hn] at h
  have := a.arc_le
  omega

end Hidden

end Directions
