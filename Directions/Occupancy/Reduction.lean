module

public import Directions.Occupancy.Thin

/-!
# The quotient phases choose one element per antipodal pair

The product set downstairs lacks exactly one element of its ambient
group. It already contains all negative squares.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B U H : Finset G} {f : G →* G} {e u v : G}

omit [DecidableEq G] in
theorem Free.mono (ha : Free e A) (hb : B ⊆ A) : Free e B :=
  fun _ h h' => ha _ (hb h) (hb h')

theorem Hyper.clear (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    f e = e := hf.sign_fixed h.sign (hh.sign_out h)

theorem Hyper.free (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    Free e (A.image f) := by
  intro t ht ht'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨v,hv,he⟩ := mem_image.mp ht'
  have hn : f u ≠ f v := fun heq => h.sign.ne
    (mul_right_cancel (he.symm.trans (heq.symm.trans (one_mul _).symm)))
  have hpair := hf.pair_size hu hv hn
  have hd : Disjoint (part A H v) (translate e (part A H u)) :=
    h.free.disjoint.mono part_sub (translate_mono _ part_sub)
  have hs : translate e (part A H u) ⊆ translate v H := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_translate_iff.mp hx
    rw [← hf.eq_iff, he, map_mul, hh.clear h hf, hf.part_eq hz]
  have hc := card_le_card (union_subset (show part A H v ⊆ translate v H from inter_subset_right) hs)
  rw [card_union_of_disjoint hd, card_translate, card_translate] at hc
  have := hh.low
  omega

theorem Hyper.half (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    2 * (A.image f).card ≤ ((ambient e A).image f).card :=
  (hh.free h hf).le (image_mono _ h.sub) (mem_image.mpr ⟨e,h.mem,hh.clear h hf⟩)
    (QuotientBy.image_group _ h.group)

theorem Hyper.product_lt (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    (A.image f * A.image f).card < 2*(A.image f).card := by
  have hle := card_le_card (subset_union_left (s₁ := A*A) (s₂ := translate e (diagonal A)))
  have hw := h.width
  unfold signed at hw
  have := hf.loss hh
  have := card_le_card (subset_mul_left A hh.group.one_mem)
  apply Nat.lt_of_mul_lt_mul_right (a := H.card)
  rw [← image_mul, ← hf.size, Nat.mul_assoc, ← hf.size]
  omega

theorem Hyper.product_card (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    (A.image f * A.image f).card + 1 = 2*(A.image f).card := by
  have hl := hh.product_lt h hf
  have he := TwoAtom.product_lower (QuotientBy.image_group f h.group)
    (image_mono _ h.sub) (by simpa using mem_image_of_mem f h.one)
    (hf.expands h.group hh) (hh.half h hf)
  omega

theorem Hyper.sat_card (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    (A*A*H).card + H.card = 2*(A*H).card := by
  have he := congrArg (· * H.card) (hh.product_card h hf)
  rwa [add_mul, one_mul, mul_assoc, ← image_mul, ← hf.size, ← hf.size] at he

theorem radial (h : Small e A) (hs : B ⊆ A) (hd : Disjoint (A*A) (translate e (diagonal B))) :
    (A*A).card + B.card ≤ (signed e A).card := by
  have hc := card_le_card (union_subset_union (Subset.refl (A*A)) (translate_mono e
    (show diagonal B ⊆ diagonal A from image_mono _ hs)))
  rwa [card_union_of_disjoint hd, card_translate, (h.free.mono hs).diagonal_card h.sign] at hc

theorem Hyper.covered (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    ∀ x ∈ A.image f, e*(x*x) ∈ A.image f * A.image f := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  by_contra hn
  have hd : Disjoint (A*A) (translate e (diagonal (part A H u))) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨w,hw,rfl⟩ := mem_translate_iff.mp hz'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    apply hn
    rw [← image_mul, ← hf.part_eq hv, ← map_mul, ← hh.clear h hf, ← map_mul]
    exact mem_image_of_mem _ hz
  have := radial h part_sub hd
  have := hf.loss hh
  have := single_size hh.group hu
  have := hh.sat_card h hf
  have := h.width
  omega

theorem Hyper.transversal (hh : Hyper (ambient e A) A H) (h : Small e A) (hf : QuotientBy H f) :
    ((ambient e A).image f).card = 2*(A.image f).card := by
  exact TwoAtom.signed_size (QuotientBy.image_group f h.group)
    (image_mono _ h.sub) (by simpa using mem_image_of_mem f h.one)
    (hf.expands h.group hh) (hh.half h hf) (hh.product_lt h hf)
    h.sign.ne h.sign.sq (hh.covered h hf)

end Signed

end Directions
