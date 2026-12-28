module

public import Directions.Occupancy.Signed

/-!
# A maximal subgroup of small expansion and its quotient

Choose a largest proper subgroup H with |AH| < |A| + |H|.
The quotient admits no further proper nontrivial subgroup with this
property. This is the hyper-atom strategy of Hamidoune, adapted here
to a signed product constraint.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Signed

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {A B U H D : Finset G} {e u v : G} {f : G →* G}

structure Candidate (U A H : Finset G) : Prop where
  group : IsFiniteSubgroup H
  sub : H ⊆ U
  proper : ¬U ⊆ H
  low : (A*H).card < A.card + H.card

structure Hyper (U A H : Finset G) : Prop extends Candidate U A H where
  max_card : ∀ D, Candidate U A D → D.card ≤ H.card

theorem Small.hyper (h : Small e A) : ∃ H, Hyper (ambient e A) A H := by
  classical
  let U := ambient e A
  let V := U.powerset.filter (Candidate U A)
  have hc : Candidate U A {1} := by
    have hsub : ({1} : Finset G) ⊆ U := singleton_subset_iff.mpr h.group.one_mem
    refine ⟨⟨by simp, ?_, ?_⟩, hsub, ?_, ?_⟩
    · simp
    · simp
    · exact fun he => h.sign.ne (mem_singleton.mp (he h.mem))
    · have heq : A * ({1} : Finset G) = A := mul_one A
      rw [heq, card_singleton]; omega
  have hv : V.Nonempty := ⟨_, mem_filter.mpr ⟨mem_powerset.mpr hc.sub, hc⟩⟩
  obtain ⟨H, hh, hm⟩ := exists_max_image V Finset.card hv
  exact ⟨H,(mem_filter.mp hh).2, fun D hD => hm D (mem_filter.mpr
    ⟨mem_powerset.mpr hD.sub, hD⟩)⟩

theorem Hyper.two (hh : Hyper (ambient e A) A H) (h : Small e A) :
    2 * H.card ≤ (A*H).card := by
  have hn : ¬A ⊆ H := fun ha => hh.proper (h.generates H hh.sub hh.group ha)
  obtain ⟨g,hg,hgn⟩ := not_subset.mp hn
  have hc := card_le_card (union_subset (subset_mul_right H h.one) (translate_subset_mul hg))
  rwa [hh.group.card_two_cosets hgn] at hc

theorem Hyper.sign_out (hh : Hyper (ambient e A) A H) (h : Small e A) : e ∉ H := by
  intro he
  have hs := subset_mul_left A hh.group.one_mem
  have ht : translate e A ⊆ A*H := by rw [mul_comm]; exact translate_subset_mul he
  have hl := card_le_card (union_subset hs ht)
  rw [card_union_of_disjoint h.free.disjoint, card_translate] at hl
  have := hh.low
  have := hh.two h
  omega

structure QuotientBy (H : Finset G) (f : G →* G) : Prop where
  group : IsFiniteSubgroup H
  eq_iff : ∀ u v : G, f u = f v ↔ u ∈ translate v H

namespace QuotientBy

theorem sign_fixed (hf : QuotientBy H f) (he : Sign e) (hn : e ∉ H) : f e = e := by
  have hh : f e * f e = 1 * 1 := by rw [← map_mul, he.sq, map_one, one_mul]
  rcases he.roots _ _ hh with h | h
  · exact (hn (by rw [← translate_one H, ← hf.eq_iff, h, map_one])).elim
  rwa [mul_one] at h

theorem image_group (f : G →* G) (hu : IsFiniteSubgroup U) :
    IsFiniteSubgroup (U.image f) := by
  refine ⟨mem_image.mpr ⟨1,hu.one_mem,map_one f⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,hu.mul_mem ha hb,map_mul f _ _⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,hu.inv_mem ha,map_inv f _⟩

theorem saturated (hf : QuotientBy H f) : u ∈ B*H ↔ f u ∈ B.image f := by
  constructor
  · intro hu
    obtain ⟨b,hb,t,ht,rfl⟩ := mem_mul.mp hu
    exact mem_image.mpr ⟨b,hb,((hf.eq_iff _ _).mpr (mem_translate ht)).symm⟩
  intro hu
  obtain ⟨b,hb,he⟩ := mem_image.mp hu
  exact translate_subset_mul hb ((hf.eq_iff _ _).mp he.symm)

theorem size (hf : QuotientBy H f) (B : Finset G) :
    (B*H).card = (B.image f).card * H.card := by
  have hm : Set.MapsTo f (↑(B*H) : Set G) ↑(B.image f) := fun _ h => hf.saturated.mp h
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_const_nat
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have he : ((B*H).filter fun u => f u = f x) = translate x H := by
    ext u
    rw [mem_filter, hf.eq_iff]
    exact and_iff_right_of_imp (fun ht => translate_subset_mul hx ht)
  rw [he, card_translate]

theorem exact_size (hf : QuotientBy H f) (hs : H ⊆ U) (hu : IsFiniteSubgroup U) :
    U.card = (U.image f).card * H.card := by
  have he : U*H = U := Subset.antisymm (TwoAtom.prod_sub hu (Subset.refl _) hs)
    (subset_mul_left _ hf.group.one_mem)
  exact (congrArg Finset.card he).symm.trans (hf.size U)

end QuotientBy

theorem preimage_group (hu : IsFiniteSubgroup U) (hd : IsFiniteSubgroup D)
    (hs : D ⊆ U.image f) : ∃ K ⊆ U, IsFiniteSubgroup K ∧
      K.image f = D ∧ ∀ x ∈ U, f x ∈ D → x ∈ K := by
  let K := U.filter (fun t => f t ∈ D)
  have hk (x : G) : x ∈ K ↔ x ∈ U ∧ f x ∈ D := mem_filter
  refine ⟨K, filter_subset .., ⟨?_, ?_, ?_⟩, ?_, fun _ h h' => (hk _).mpr ⟨h,h'⟩⟩
  · exact (hk _).mpr ⟨hu.one_mem, by rw [map_one]; exact hd.one_mem⟩
  · intro x y hx hy
    obtain ⟨hx,hx'⟩ := (hk _).mp hx
    obtain ⟨hy,hy'⟩ := (hk _).mp hy
    exact (hk _).mpr ⟨hu.mul_mem hx hy, by rw [map_mul]; exact hd.mul_mem hx' hy'⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := (hk _).mp hx
    exact (hk _).mpr ⟨hu.inv_mem hx, by rw [map_inv]; exact hd.inv_mem hx'⟩
  · refine Subset.antisymm (image_subset_iff.mpr (fun x hx => ((hk _).mp hx).2)) ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs hz)
    exact mem_image_of_mem _ ((hk _).mpr ⟨hx,hz⟩)

theorem QuotientBy.expands (hf : QuotientBy H f) (hu : IsFiniteSubgroup U)
    (hh : Hyper U A H) : TwoAtom.Expands (U.image f) (A.image f) := by
  intro D hs hd hbig hn
  by_contra! hl
  obtain ⟨K,hK,hg,he,hm⟩ := preimage_group hu hd hs
  have hH : H ⊆ K := by
    intro x hx
    apply hm _ (hh.sub hx)
    have h1 : f x = f 1 := (hf.eq_iff _ _).mpr (by rwa [translate_one])
    rw [h1,map_one]
    exact hd.one_mem
  have hne : ¬ U ⊆ K := fun ht => hn ((image_mono f ht).trans he.subset)
  have hcard := hf.exact_size hH hg
  rw [he] at hcard
  have hs' := hf.size (A*K)
  have hsat : K*H = K := Subset.antisymm (TwoAtom.prod_sub hg (Subset.refl _) hH)
    (subset_mul_left _ hh.group.one_mem)
  rw [mul_assoc, hsat, image_mul, he] at hs'
  have hle := Nat.mul_le_mul_right H.card (show (A.image f * D).card + 1 ≤
    (A.image f).card + D.card from hl)
  rw [add_mul, one_mul, add_mul, ← hs', ← hcard, ← hf.size] at hle
  have := hh.low
  have hmax := hh.max_card K ⟨hg,hK,hne,by omega⟩
  have := card_pos.mpr hh.group.nonempty
  have := Nat.mul_le_mul_right H.card hbig
  omega

end Signed

end Directions
