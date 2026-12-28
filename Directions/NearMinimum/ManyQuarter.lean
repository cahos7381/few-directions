module

public import Directions.NearMinimum.MultiUpper

/-!
# Orthogonal contacts force many interior points

These bounds hold even when one vertex was temporarily restored.
The structure lemma is independent of the one-interior hypotheses.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {P A : Finset ℂ} {p t u : ℂ} {n : ℕ}

theorem odd_asymmetric (hn : Odd P.card) (hz : 0 ∉ P) : ∃ x ∈ P, -x ∉ P := by
  by_contra! h
  have he : P.image (-·) = P := eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (card_image_of_injective _ neg_injective).ge
  have h0 : (∏ x ∈ P, x) ≠ 0 :=
    prod_ne_zero_iff.mpr fun x hx e => hz (e ▸ hx)
  have hh := prod_image (g := fun x : ℂ => -x) (f := fun x => x) neg_injective.injOn
    (s := P)
  have ep : (∏ x ∈ P, -x) = ∏ x ∈ P, (-1)*x := by simp
  rw [he,ep,prod_mul_distrib,prod_const,hn.neg_one_pow,neg_one_mul] at hh
  exact h0 (neg_eq_self.mp hh.symm)

namespace Chord

theorem quarter_many (hp : p ∈ P) (hg : General P) (hs : 3 ≤ P.card)
    (hm : (roots n \ P).card ≤ 7)
    (hn : 0 < n) (ho : ‖p‖ ≠ 1) (ht : t ∈ roots n) (hu : u ∈ roots n)
    (hta : t ∈ P) (hua : u ∈ P) (hne : t ≠ u)
    (ht' : Touch p t) (hu' : Touch p u) (hr : t^2+u^2 = 0) :
    n ≤ 4*((innerPoints P).card + 9) := by
  obtain ⟨he,hI⟩ := orthogonal_roots hn ht hu hr
  have hc := rotate_cover hn he hI (ht'.square_radius hu' hne hr)
  have hsub : (roots n).filter (fun t => 1 ≤ (t*conj p).re) ⊆
      (roots n \ P) ∪ ({t,u} ∪ innerPoints P) := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    by_cases hx' : x ∈ P
    · apply mem_union_right
      rcases hd.eq_or_lt with h|h
      · rcases ht'.unique hu' hne ((contact (roots_unit hn hx)).mpr h.symm) with rfl|rfl <;> simp
      apply mem_union_right
      refine mem_inner.mpr ⟨hx',?_⟩
      by_contra hi
      exact behind ht' hu' hne (roots_unit hn ht) (roots_unit hn hu) (roots_unit hn hx)
        ho h hp hta hua (hg.vertex_of_not_interior hx' hi (hg.hull_interior hs))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
  have hl := (card_le_card hsub).trans (card_union_le ..)
  have hl' := card_union_le ({t,u} : Finset ℂ) (innerPoints P)
  rw [card_pair hne] at hl'
  omega

theorem Saturated.not_quarter (h : Saturated A p n) (hp : p ∈ P) (hg : General P)
    (hs : 3 ≤ P.card) (ha : A ⊆ P ∨ -p ∈ P) (hm : (A \ P).card ≤ 1)
    (hl : 4*((innerPoints P).card + 9) < n)
    (ht : t ∈ A) (hu : u ∈ A) (hn : t ≠ u) (ht' : Touch p t) (hu' : Touch p u) :
    t^2+u^2 ≠ 0 := by
  intro hr
  have hm' : (roots n \ P).card ≤ 7 := by
    have hs : roots n \ P ⊆ (roots n \ A) ∪ (A \ P) := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_sdiff.mp hx
      by_cases he : x ∈ A
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
    exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add h.holes hm)
  have he := (orthogonal_roots h.pos (h.sub ht) (h.sub hu) hr).1
  have ht₁ := h.neg_contact ht hu hn ht' hu' he
  have hu₁ := h.neg_contact hu ht hn.symm hu' ht' he
  apply hl.not_ge
  by_cases htu : t ∈ P ∧ u ∈ P
  · exact quarter_many hp hg hs hm' h.pos h.off (h.sub ht) (h.sub hu)
      htu.1 htu.2 hn ht' hu' hr
  have hp' := ha.resolve_left (fun h => htu ⟨h ht,h hu⟩)
  have hh := (two_sides hm ht hu ht₁ hu₁ (unit_ne (roots_unit h.pos (h.sub ht)))
    (unit_ne (roots_unit h.pos (h.sub hu))) (ht'.not_opposite hu' hn)).resolve_left htu
  exact quarter_many hp' hg hs hm' h.pos (by rw [norm_neg]; exact h.off)
    (h.sub ht₁) (h.sub hu₁) hh.1 hh.2 (neg_injective.ne hn) ht'.neg hu'.neg
    (by rwa [neg_sq,neg_sq])

theorem Saturated.full_many (h : Saturated A p n) (hp : p ∈ P) (hg : General P)
    (hs : 3 ≤ P.card) (ha : A ⊆ P ∨ -p ∈ P) (hm : (A \ P).card ≤ 1)
    (hl : 4*((innerPoints P).card + 9) < n) (he : Even A.card) :
    A = roots n := by
  obtain ⟨t,ht,u,hu,hn,ht',hu'⟩ := h.contacts
  have hr := h.not_quarter hp hg hs ha hm hl ht hu hn ht' hu'
  have hc := h.one_hole ht hu hn ht' hu' hr
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (fun hh => hne (Subset.antisymm h.sub hh))
  have hy := h.sub (h.only_axis ht hu hn ht' hu' hr hx hx').1
  have he' : Even n := by
    by_contra hodd
    rw [mem_roots h.pos,(Nat.not_even_iff_odd.mp hodd).neg_pow,
      (mem_roots h.pos).mp hx] at hy
    norm_num at hy
  have hh := card_sdiff_add_card_eq_card h.sub
  rw [card_roots h.pos] at hh
  have hpos := card_pos.mpr (show (roots n \ A).Nonempty from ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
  rw [Nat.even_iff] at he he'
  omega

end Chord

end Directions
