module

public import Directions.Occupancy.Atom

/-!
# From |AA| < 5|A|/3 to one or two dense cosets

The quantitative slack 9 is convenient when we subsequently insist on
distinct factors. The subgroup is obtained by the one-atom argument.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {H A : Finset G} {g x y : G}

namespace IsFiniteSubgroup

theorem double_mul (h : IsFiniteSubgroup H) (g : G) :
    (H ∪ translate g H) * (H ∪ translate g H) =
      H ∪ translate g H ∪ translate (g * g) H := by
  rw [union_mul, mul_union, mul_union, h.mul_self, mul_translate, h.mul_self,
    ← translate_mul, h.mul_self, h.mul_coset]
  ext
  simp only [mem_union]
  tauto

theorem double_group (h : IsFiniteSubgroup H) (hgg : g * g ∈ H) :
    IsFiniteSubgroup (H ∪ translate g H) := by
  have hmul : (H ∪ translate g H) * (H ∪ translate g H) = H ∪ translate g H := by
    rw [h.double_mul, h.translate_eq hgg, union_eq_left.mpr (subset_union_left ..)]
  have hclosed : ∀ {x y}, x ∈ H ∪ translate g H → y ∈ H ∪ translate g H →
      x * y ∈ H ∪ translate g H :=
    fun {_ _} hx hy => hmul.subset (mul_mem_mul hx hy)
  refine ⟨mem_union_left _ h.one_mem, hclosed, ?_⟩
  intro x hx
  rcases mem_union.mp hx with hm | hm
  · exact mem_union_left _ (h.inv_mem hm)
  · have ht : x * x ∈ H := by
      have := mul_mem_mul hm hm
      rwa [h.mul_coset, h.translate_eq hgg] at this
    have := hclosed hx (mem_union_left _ (h.inv_mem ht))
    simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] using this

theorem large_of_three (h : IsFiniteSubgroup H) (h1 : 1 ∈ A)
    (hg : g ∈ A) (hgn : g ∉ H) (hx : x ∈ A) (hxn : x ∉ H ∪ translate g H) :
    3 * H.card ≤ (A * H).card := by
  have hneq : translate g H ≠ translate x H :=
    fun he => hxn (mem_union_right _ (he.symm ▸ self_mem_translate h.one_mem))
  have hd : Disjoint (H ∪ translate g H) (translate x H) :=
    disjoint_union_left.mpr ⟨h.disjoint_of_notMem (fun hn => hxn (mem_union_left _ hn)),
      h.disjoint_of_ne hneq⟩
  have hs : H ∪ translate g H ∪ translate x H ⊆ A * H :=
    union_subset (union_subset (subset_mul_right H h1) (translate_subset_mul hg))
      (translate_subset_mul hx)
  have he := card_le_card hs
  rw [card_union_of_disjoint hd, h.card_two_cosets hgn, card_translate] at he
  omega

theorem card_three_cosets (h : IsFiniteSubgroup H) (hg : g ∉ H) (hgg : g * g ∉ H) :
    (H ∪ translate g H ∪ translate (g * g) H).card = 3 * H.card := by
  have hneq : translate g H ≠ translate (g * g) H := by
    intro he
    have ht : g * g ∈ translate g H := he.symm ▸ self_mem_translate h.one_mem
    exact hg (mem_translate_self.mp ht)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨h.disjoint_of_notMem hgg, h.disjoint_of_ne hneq⟩), h.card_two_cosets hg, card_translate]
  omega

end IsFiniteSubgroup

/-- A normalized set lies in one dense coset, or in two cosets of a
smaller subgroup. In the latter case the three product cosets are distinct. -/
theorem small_product (h1 : 1 ∈ A) (hsmall : 3 * (A * A).card + 9 ≤ 5 * A.card) :
    ∃ H : Finset G, IsFiniteSubgroup H ∧
      ((A ⊆ H ∧ H.card + 2 < 2 * A.card) ∨
      ∃ g ∈ A, g ∉ H ∧ g * g ∉ H ∧ A ⊆ H ∪ translate g H ∧
        3 * H.card + 2 < 2 * A.card) := by
  let U := Subgroup.closure (A : Set G)
  have ha : ∀ a ∈ A, a ∈ U := fun _ hx => Subgroup.subset_closure hx
  by_cases hgap : ∃ u ∈ U, u ∉ A * A
  · obtain ⟨H, hh, hmin⟩ := Atom.subgroup_atom h1 ha hgap
    have haH : ¬ A ⊆ H := by
      intro hs
      have hu : U ≤ hh.subgroup := (Subgroup.closure_le _).mpr hs
      obtain ⟨x, hx, hn⟩ := hmin.gap
      exact hn (subset_mul_right _ h1 (hu hx))
    obtain ⟨g, hg, hgn⟩ := not_subset.mp haH
    have hl := hmin.least A ⟨⟨1, h1⟩, ha, hgap⟩
    have hle := card_le_card (subset_mul_left A hh.one_mem)
    have hs : A ⊆ H ∪ translate g H := by
      intro x hx
      by_contra hn
      have := hh.large_of_three h1 hg hgn hx hn
      omega
    have hgg : g * g ∉ H := by
      intro he
      have hu : U ≤ (hh.double_group he).subgroup := (Subgroup.closure_le _).mpr hs
      obtain ⟨x, hx, hn⟩ := hmin.gap
      exact hn (union_subset (subset_mul_right H h1) (translate_subset_mul hg) (hu hx))
    refine ⟨H, hh, Or.inr ⟨g, hg, hgn, hgg, hs, ?_⟩⟩
    have hc := card_le_card (union_subset (subset_mul_right H h1) (translate_subset_mul hg))
    rw [hh.card_two_cosets hgn] at hc
    omega
  · push Not at hgap
    have hs := Atom.prod_sub ha ha
    refine ⟨A * A, ⟨hgap _ U.one_mem,
      fun {_ _} hx hy => hgap _ (U.mul_mem (hs _ hx) (hs _ hy)),
      fun {_} hx => hgap _ (U.inv_mem (hs _ hx))⟩,
      Or.inl ⟨subset_mul_right _ h1, ?_⟩⟩
    have := card_pos.mpr (show A.Nonempty from ⟨1, h1⟩)
    omega

end Directions
