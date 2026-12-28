module

public import Directions.NearMinimum.SecantCount

/-!
# Choosing the missing endpoint of every secant

Each missing vertex has a retained partner, and two distinct retained
vertices cannot be partners. The subset of missing near endpoints
determines all other omissions.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo

open Twin Chord

variable {A D B : Finset ℂ} {p x y : ℂ} {h : ℕ}

def dropped (h : ℕ) (p : ℂ) (D : Finset ℂ) :=
  D ∪ (heads h p \ D).image (partner p)

def keep (h : ℕ) (p : ℂ) (D : Finset ℂ) := roots h \ dropped h p D

structure Balanced (h : ℕ) (p : ℂ) (A : Finset ℂ) : Prop extends External h p where
  sub : A ⊆ roots h
  free : ∀ x ∈ A, ∀ y ∈ A, Through p x y → x = y
  charge : ∀ x ∈ roots h, x ∉ A → ∃ y ∈ A, Through p x y

theorem balanced_of_saturated (hS : Saturated A p h) (hg : General (insert p A)) :
    Balanced h p A := by
  obtain ⟨t,ht,_,_,_,ht',_⟩ := hS.contacts
  refine ⟨⟨hS.pos,ht'.outside (roots_unit hS.pos (hS.sub ht)) hS.off⟩,hS.sub,?_,hS.charge⟩
  intro x hx y hy hc
  exact by_contra fun e => hc.forbidden hg (mem_insert_self ..) (mem_insert_of_mem hx)
    (mem_insert_of_mem hy) (roots_unit hS.pos (hS.sub hx)) (roots_unit hS.pos (hS.sub hy)) hS.off e

namespace External

theorem dropped_sub (_e : External h p) (hd : D ⊆ heads h p) : dropped h p D ⊆ roots h := by
  apply union_subset (fun _ hx => (mem_heads.mp (hd hx)).1)
  exact image_subset_iff.mpr (fun _ hx => (mem_heads.mp (mem_sdiff.mp hx).1).2.2)

theorem far_side (e : External h p) (hx : x ∈ (heads h p \ D).image (partner p)) :
    (x*conj p).re < 1 := by
  obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
  exact e.side (mem_sdiff.mp hy).1

theorem dropped_size (e : External h p) (hd : D ⊆ heads h p) :
    (dropped h p D).card = (heads h p).card := by
  have hs : Disjoint D ((heads h p \ D).image (partner p)) := by
    exact disjoint_left.mpr fun _ hx hy => (e.far_side hy).not_ge (mem_heads.mp (hd hx)).2.1.le
  rw [dropped,card_union_of_disjoint hs,
    card_image_of_injOn (e.inj.mono (coe_subset.mpr sdiff_subset)),card_sdiff_of_subset hd]
  have := card_le_card hd
  omega

theorem keep_size (e : External h p) (hd : D ⊆ heads h p) :
    (keep h p D).card + (heads h p).card = h := by
  rw [←e.dropped_size hd,keep,card_sdiff_add_card_eq_card (e.dropped_sub hd),card_roots e.pos]

theorem near_kept (e : External h p) (hx : x ∈ arc h p) :
    x ∈ keep h p D ↔ x ∉ D := by
  rw [keep,mem_sdiff,dropped,mem_union]
  obtain ⟨hx,hu⟩ := mem_arc.mp hx
  exact ⟨fun h hd => h.2 (Or.inl hd),fun h => ⟨hx,not_or.mpr
    ⟨h,fun hn => hu.not_ge (e.far_side hn).le⟩⟩⟩

theorem far_kept (e : External h p) (hd : D ⊆ heads h p) (hx : x ∈ heads h p) :
    partner p x ∈ keep h p D ↔ x ∈ D := by
  rw [keep,mem_sdiff,dropped,mem_union]
  constructor
  · intro h
    exact by_contra fun hn => h.2 (Or.inr (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,hn⟩)))
  intro h
  refine ⟨(mem_heads.mp hx).2.2,not_or.mpr ⟨fun he =>
    (e.side hx).not_ge (mem_heads.mp (hd he)).2.1.le,?_⟩⟩
  intro ht
  obtain ⟨y,hy,he⟩ := mem_image.mp ht
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
  exact h₂ ((e.inj h₁ hx he).symm ▸ h)

theorem balanced (e : External h p) (hd : D ⊆ heads h p) : Balanced h p (keep h p D) := by
  have fs {x y : ℂ} (hx : x ∈ keep h p D) (hy : y ∈ keep h p D) (hc : Through p x y)
      (hx' : x ∈ heads h p) : False := by
    have h₁ := (e.near_kept (mem_filter.mp hx').1).mp hx
    have h₂ := hc.partner_eq (roots_unit e.pos (mem_heads.mp hx').1) e.off
    exact h₁ ((e.far_kept hd hx').mp (by rwa [h₂]))
  refine ⟨e,sdiff_subset,?_,?_⟩
  · intro x hx y hy hc
    by_contra hn
    rcases e.orient (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hn hc with h|h
    · exact fs hx hy hc h
    exact fs hy hx hc.swap h
  intro x hx hne
  have hm : x ∈ dropped h p D := by_contra (fun hn => hne (mem_sdiff.mpr ⟨hx,hn⟩))
  rcases mem_union.mp hm with h|h
  · exact ⟨_,(e.far_kept hd (hd h)).mpr h,through_partner (roots_unit e.pos hx) e.off⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
  exact ⟨_,(e.near_kept (mem_filter.mp h₁).1).mpr h₂,
    (through_partner (roots_unit e.pos (mem_heads.mp h₁).1) e.off).swap⟩

end External

namespace Balanced

theorem kept (b : Balanced h p A) (hx : x ∈ roots h) (ht : Touch p x) : x ∈ A := by
  by_contra hn
  obtain ⟨y,hy,hc⟩ := b.charge x hx hn
  exact hn ((through_unique b.off (roots_unit b.pos hx) hc ht) ▸ hy)

theorem general (b : Balanced h p A) : General (insert p A) := by
  have hu : ∀ x ∈ A, ‖x‖ = 1 := fun x hx => roots_unit b.pos (b.sub hx)
  apply Filling.general_fan hu
  intro x hx y hy he
  by_contra hn
  exact hn (b.free x hx y hy (secant_of_fan b.off (hu _ hx) (hu _ hy) hn he))

theorem recover (b : Balanced h p A) : A = keep h p (heads h p \ A) := by
  let D := heads h p \ A
  have hf {x y : ℂ} (hx : x ∈ heads h p) (hy : y ∈ A) (hc : Through p x y) (hn : x ≠ y) :
      x ∈ D := mem_sdiff.mpr ⟨hx,fun ha => hn (b.free x ha y hy hc)⟩
  ext x
  constructor
  · intro hx
    refine mem_sdiff.mpr ⟨b.sub hx,?_⟩
    intro hm
    rcases mem_union.mp hm with h|h
    · exact (mem_sdiff.mp h).2 hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
    exact h₂ (hf h₁ hx (through_partner (roots_unit b.pos (mem_heads.mp h₁).1) b.off)
      (b.toExternal.different h₁))
  intro ht
  obtain ⟨hx,hn⟩ := mem_sdiff.mp ht
  by_contra he
  obtain ⟨y,hy,hc⟩ := b.charge x hx he
  have hne : x ≠ y := fun h => he (h.symm ▸ hy)
  apply hn
  rcases b.toExternal.orient hx (b.sub hy) hne hc with h|h
  · exact mem_union_left _ (hf h hy hc hne)
  exact mem_union_right _ (mem_image.mpr ⟨y,mem_sdiff.mpr
    ⟨h,fun e => (mem_sdiff.mp e).2 hy⟩,hc.swap.partner_eq (roots_unit b.pos (b.sub hy)) b.off⟩)

end Balanced

end Solo

end Directions
