module

public import Directions.Occupancy.Partners

/-!
# Inverse theorem for signed products below doubling two

No layer is left partially filled in the product: if a square layer
were thin, the negative squares in its partner layer would exceed the
budget. It follows that less than half a layer was deleted overall.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B U H : Finset G} {f : G →* G} {e u v : G}

theorem Hyper.signed_sub (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    signed e A ⊆ A*A*H := by
  refine union_subset (subset_mul_left (A*A) hh.group.one_mem) ?_
  intro z hz
  obtain ⟨t, ht, rfl⟩ := mem_translate_iff.mp hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
  rw [hf.saturated, image_mul, map_mul, hh.clear h hf, map_mul]
  exact hh.covered h hf _ (mem_image_of_mem _ hu)

theorem Hyper.no_thin (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f)
    (hu : u ∈ A) (ht : Thin A H u) : False := by
  obtain ⟨z,hz,hn,he⟩ := (hh.reduced h hf).partner (mem_image_of_mem f hu)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  let Y := part A H v
  have hs : translate e (diagonal Y) ⊆ translate (u*u) H := by
    intro w hw
    obtain ⟨t,ht',rfl⟩ := mem_translate_iff.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht'
    rw [← hf.eq_iff, map_mul, hh.clear h hf, map_mul, hf.part_eq hy, he, map_mul]
  have hsub : translate e (diagonal Y) ⊆ signed e A :=
    (translate_mono _ (image_mono (fun x => x*x) part_sub)).trans (subset_union_right ..)
  let M := (A*A*H) \ signed e A
  have hm : M ⊆ translate (u*u) H :=
    (sdiff_subset_sdiff (Subset.refl _) (subset_union_left ..)).trans (hf.missing_sub hh hu ht)
  have hd : Disjoint M (translate e (diagonal Y)) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (hsub h₂)
  have hle := card_le_card (union_subset hm hs)
  rw [card_union_of_disjoint hd, card_translate,
    (h.free.mono (show Y ⊆ A from part_sub)).diagonal_card h.sign, card_translate] at hle
  have hcard : M.card + (signed e A).card = (A*A*H).card :=
    card_sdiff_add_card_eq_card (hh.signed_sub h hf)
  have hlow := hf.pair_size hv hu hn
  have := single_size hh.group hu
  have := hh.sat_card h hf
  have := h.width
  unfold Thin at ht
  unfold Y at hle
  omega

theorem Hyper.saturated (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    A*A*H = A*A := by
  refine Subset.antisymm ?_ (subset_mul_left _ hh.group.one_mem)
  intro z hz
  by_contra hn
  obtain ⟨u,hu,ht,_⟩ := hf.sparse hh (mem_sdiff.mpr ⟨hz,hn⟩)
  exact hh.no_thin h hf hu ht

theorem Hyper.signed_eq (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    signed e A = A*A :=
  Subset.antisymm ((hh.signed_sub h hf).trans (hh.saturated h hf).subset) (subset_union_left ..)

theorem Hyper.holes (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    2*((A*H).card - A.card) < H.card := by
  have ht := hh.sat_card h hf
  rw [hh.saturated h hf, ← hh.signed_eq h hf] at ht
  have := h.width
  have := card_pos.mpr hh.group.nonempty
  omega

theorem Hyper.count (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    (signed e A).card = (2*(A.image f).card-1) * H.card := by
  have he := hf.size (A*A)
  rw [hh.saturated h hf, image_mul] at he
  rw [hh.signed_eq h hf, he, ← hh.product_card h hf, Nat.add_sub_cancel]

theorem Hyper.order (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    (ambient e A).card = 2*((A.image f).card * H.card) := by
  rw [hf.exact_size hh.sub h.group, hh.transversal h hf, Nat.mul_assoc]

theorem Hyper.unique_missing (hh : Hyper (ambient e A) A H) (h : Small e A)
    (hf : QuotientBy H f) :
    ∃ z ∈ ambient e A, ambient e A \ signed e A = translate z H := by
  have hs : signed e A ⊆ ambient e A :=
    (hh.signed_eq h hf).subset.trans (subset_union_left ..)
  have hc := card_sdiff_add_card_eq_card hs
  have he := hh.sat_card h hf
  rw [hh.saturated h hf, ← hh.signed_eq h hf, hf.size A] at he
  have ht := hh.order h hf
  have hp := card_pos.mpr hh.group.nonempty
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (ambient e A \ signed e A).card by omega)
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  refine ⟨z,hz,(eq_of_subset_of_card_le ?_ (by rw [card_translate]; omega)).symm⟩
  intro y hy
  obtain ⟨t,ht',rfl⟩ := mem_translate_iff.mp hy
  refine mem_sdiff.mpr ⟨h.group.mul_mem hz (hh.sub ht'),fun he' => hn ?_⟩
  rw [hh.signed_eq h hf] at he' ⊢
  have := mul_mem_mul he' (hh.group.inv_mem ht')
  rwa [hh.saturated h hf, mul_inv_cancel_right] at this

end Signed

end Directions
