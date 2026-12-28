module

public import Directions.NearMinimum.SecantPick

/-!
# Attaining the equality bound for all balanced deletions

The old directions seen from the pole come from two contacts and
one retained endpoint per missing root. The strict arc still counts
the interior points after deleting the chosen endpoints.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Solo.Balanced

open Chord Twin Apex

variable {A T : Finset ℂ} {h r : ℕ} {p t u x : ℂ}

theorem not_mem (b : Balanced h p A) : p ∉ A :=
  fun hx => b.off (roots_unit b.pos (b.sub hx))

theorem mate (b : Balanced h p A) (hx : x ∈ roots h \ A) : partner p x ∈ A := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,hc⟩ := b.charge _ hx hn
  rwa [hc.partner_eq (roots_unit b.pos hx) b.off]

theorem partner_inv (b : Balanced h p A) (hx : x ∈ roots h \ A) :
    partner p (partner p x) = x :=
  (through_partner (roots_unit b.pos (mem_sdiff.mp hx).1) b.off).swap.partner_eq
    (roots_unit b.pos (b.sub (b.mate hx))) b.off

theorem non_touch (b : Balanced h p A) (hx : x ∈ roots h \ A) :
    ¬Touch p (partner p x) := by
  intro ht
  have he := through_unique b.off (roots_unit b.pos (b.sub (b.mate hx))) ht
    (through_partner (roots_unit b.pos (mem_sdiff.mp hx).1) b.off).swap
  exact (mem_sdiff.mp hx).2 (he ▸ b.mate hx)

theorem shared (b : Balanced h p A) (a : OneLayer A h) (ht : t ∈ roots h)
    (hu : u ∈ roots h) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    (roots h \ A).card + 2 ≤ (codes A ∩ A.image (fan p)).card := by
  let T := (roots h \ A).image (partner p)
  let B := T ∪ {t,u}
  have hs : B ⊆ A := union_subset (image_subset_iff.mpr (fun _ hx => b.mate hx))
    (insert_subset (b.kept ht ht') (singleton_subset_iff.mpr (b.kept hu hu')))
  have hinj : Set.InjOn (partner p) ↑(roots h \ A) := by
    intro x hx y hy h
    rw [←b.partner_inv hx,h,b.partner_inv hy]
  have hd : Disjoint T {t,u} := by
    apply disjoint_left.mpr
    intro y hy hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [mem_insert,mem_singleton] at hm
    exact b.non_touch hx (hm.elim (fun h => h.symm ▸ ht') (fun h => h.symm ▸ hu'))
  have hr {x y : ℂ} (hx : x ∈ roots h) (hy : y ∈ roots h) (hc : Through p x y) :
      fan p x ∈ codes A := by
    rw [a.dirs,hc.fan_eq (roots_unit b.pos hx) b.off]
    exact mem_image.mpr ⟨_,mul_mem_roots b.pos hx hy,neg_one_mul _⟩
  have hl : B.image (fan p) ⊆ codes A ∩ A.image (fan p) := by
    refine subset_inter (image_subset_iff.mpr ?_) (image_mono _ hs)
    intro x hx
    rcases mem_union.mp hx with e|e
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp e
      have hw' := (mem_sdiff.mp hw).1
      exact hr (b.sub (b.mate hw)) hw' (through_partner (roots_unit b.pos hw') b.off).swap
    rw [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl
    · exact hr ht ht ht'
    exact hr hu hu hu'
  have hv := card_le_card hl
  have hi := b.general.fan_injective (mem_insert_self p A) (subset_insert p A) b.not_mem
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr hs)),
    card_union_of_disjoint hd,card_pair hn,card_image_of_injOn hinj] at hv
  exact hv

theorem directions (b : Balanced h p A) (a : OneLayer A h) (ht : t ∈ roots h)
    (hu : u ∈ roots h) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    (lines (insert p A)).card+4 = 2*(insert p A).card := by
  have hm := b.shared a ht hu hn ht' hu'
  have hl := one_layer_external b.general (subset_insert ..) (mem_insert_self ..) b.off b.pos a
  have hi := b.general.fan_injective (mem_insert_self p A) (subset_insert p A) b.not_mem
  have hc := card_sdiff_add_card_eq_card b.sub
  have hu' := card_union_add_card_inter (codes A) (A.image (fan p))
  rw [card_image_of_injOn hi,a.card b.pos,←codes_insert b.not_mem] at hu'
  rw [card_roots b.pos] at hc
  rw [card_lines,card_insert_of_notMem b.not_mem]
  omega

theorem inner (b : Balanced h p A) (hm : 3 ≤ (insert p A).card)
    (ht : t ∈ roots h) (hu : u ∈ roots h) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    innerPoints (insert p A) = arc h p ∩ A := by
  have hq : p ∈ insert p A := mem_insert_self ..
  have hs : A ⊆ insert p A := subset_insert ..
  ext z
  constructor
  · intro hz
    have he := inner_not_vertex hz
    rcases mem_insert.mp (mem_inner.mp hz).1 with rfl|hz
    · exfalso
      apply he (furthest b.general hq b.nz ?_)
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact le_rfl
      rw [roots_unit b.pos (b.sub hy)]
      exact b.outside.le
    refine mem_inter.mpr ⟨mem_arc.mpr ⟨b.sub hz,?_⟩,hz⟩
    by_contra! hl
    apply he (Moving.unit_visible b.general (hs hz) (roots_unit b.pos (b.sub hz)) ?_)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact Or.inr hl
    exact Or.inl (roots_unit b.pos (b.sub hy))
  intro hz
  obtain ⟨ha,hz⟩ := mem_inter.mp hz
  refine mem_inner.mpr ⟨hs hz,?_⟩
  by_contra hi
  exact behind ht' hu' hn (roots_unit b.pos ht) (roots_unit b.pos hu)
    (roots_unit b.pos (b.sub hz)) b.off (mem_arc.mp ha).2 hq (hs (b.kept ht ht'))
    (hs (b.kept hu hu')) (b.general.vertex_of_not_interior (hs hz) hi (b.general.hull_interior hm))

end Solo.Balanced

end Directions
