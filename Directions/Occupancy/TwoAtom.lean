module

public import Directions.Occupancy.SmallProduct

/-!
# Two-atoms for a finite ambient subgroup

A finite version of the isoperimetric argument of Hamidoune. Requiring
both the fragment and its exterior to have at least two elements gives
the intersection bound one. Two-atoms are then subgroups or Sidon sets.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace TwoAtom

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {U A X Y D : Finset G} {g : G}

def Sidon (U X : Finset G) : Prop := ∀ g ∈ U, ∀ t ∈ U, g ≠ t →
  (translate g X ∩ translate t X).card ≤ 1

def Generates (U A : Finset G) : Prop := ∀ D ⊆ U, IsFiniteSubgroup D → A ⊆ D → U ⊆ D

/-- No proper nontrivial subgroup with growth at most |D|-1. -/
def Expands (U A : Finset G) : Prop := ∀ D ⊆ U, IsFiniteSubgroup D →
  2 ≤ D.card → ¬U ⊆ D → A.card + D.card ≤ (A*D).card

structure Valid (U A X : Finset G) : Prop where
  big : 2 ≤ X.card
  sub : X ⊆ U
  ext : (A*X).card + 2 ≤ U.card

structure Minimal (U A X : Finset G) : Prop extends Valid U A X where
  least : ∀ Y, Valid U A Y → (A*X).card + Y.card ≤ (A*Y).card + X.card
  smallest : ∀ Y, Valid U A Y → (A*Y).card + X.card ≤ (A*X).card + Y.card →
    X.card ≤ Y.card

theorem exists_minimal (h1 : 1 ∈ A) (had : Valid U A X) : ∃ Y, Minimal U A Y := by
  classical
  let B (k : ℕ) := ∃ S, Valid U A S ∧ (A * S).card - S.card = k
  have he : ∃ k, B k := ⟨_, X, had, rfl⟩
  let C (n : ℕ) := ∃ S, Valid U A S ∧ (A * S).card - S.card = Nat.find he ∧ S.card = n
  have he' : ∃ n, C n := by
    obtain ⟨S, hS, hd⟩ := Nat.find_spec he
    exact ⟨_, S, hS, hd, rfl⟩
  obtain ⟨Y, hY, hd, hc⟩ := Nat.find_spec he'
  have hYle := card_le_card (subset_mul_right Y h1)
  have hl : ∀ S, Valid U A S → (A*Y).card + S.card ≤ (A*S).card + Y.card := by
    intro S hS
    have hle := card_le_card (subset_mul_right S h1)
    have := Nat.find_min' he (show B ((A * S).card - S.card) from ⟨S, hS, rfl⟩)
    omega
  refine ⟨Y, hY, hl, ?_⟩
  intro S hS hle
  rw [hc]
  exact Nat.find_min' he' (show C S.card from ⟨S, hS, by have := hl S hS; omega, rfl⟩)

theorem prod_sub (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (hx : X ⊆ U) :
    A*X ⊆ U := (mul_subset_mul ha hx).trans hu.mul_self.subset

theorem inv_sub (hu : IsFiniteSubgroup U) (ha : A ⊆ U) : A⁻¹ ⊆ U := by
  intro z hz
  obtain ⟨a, ha', rfl⟩ := mem_inv.mp hz
  exact hu.inv_mem (ha ha')

theorem Minimal.shift (hx : Minimal U A X) (hu : IsFiniteSubgroup U) (hg : g ∈ U) :
    Minimal U A (translate g X) := by
  have hs : translate g X ⊆ U := (translate_subset_mul hg).trans (prod_sub hu (Subset.refl _) hx.sub)
  refine ⟨⟨?_, hs, ?_⟩, ?_, ?_⟩ <;> simp only [mul_translate, card_translate]
  · exact hx.big
  · exact hx.ext
  · exact hx.least
  · exact hx.smallest

theorem normalized (hu : IsFiniteSubgroup U) (h1 : 1 ∈ A) (had : Valid U A X) :
    ∃ Y, Minimal U A Y ∧ 1 ∈ Y := by
  obtain ⟨Y, hy⟩ := exists_minimal h1 had
  obtain ⟨y, hy'⟩ := card_pos.mp (show 0 < Y.card by have := hy.big; omega)
  exact ⟨_, hy.shift hu (hu.inv_mem (hy.sub hy')), by simpa using mem_translate (x := y⁻¹) hy'⟩

theorem Minimal.complement (hx : Minimal U A X) (hu : IsFiniteSubgroup U) (ha : A ⊆ U) :
    (A*X).card + X.card ≤ U.card := by
  let D := U \ (A*X)
  have hD : D.card + (A*X).card = U.card := card_sdiff_add_card_eq_card (prod_sub hu ha hx.sub)
  have hd : D⁻¹ ⊆ U := inv_sub hu sdiff_subset
  have hdis : Disjoint (A * D⁻¹) X⁻¹ := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨a, ha', y, hy, rfl⟩ := mem_mul.mp hz
    obtain ⟨b, hb, rfl⟩ := mem_inv.mp hy
    obtain ⟨x, hx', he⟩ := mem_inv.mp hz'
    have he' : a * x = b := by
      have hm := congrArg (· * b) he
      rw [mul_assoc, inv_mul_cancel, mul_one, mul_comm x⁻¹] at hm
      rw [← hm, mul_assoc, inv_mul_cancel, mul_one]
    exact (mem_sdiff.mp hb).2 (he' ▸ mul_mem_mul ha' hx')
  have ht := card_le_card (union_subset (prod_sub hu ha hd) (inv_sub hu hx.sub))
  rw [card_union_of_disjoint hdis, card_inv] at ht
  have hc : (D⁻¹).card = D.card := card_inv _
  have hh := hx.big
  have he := hx.ext
  have hv : Valid U A D⁻¹ := ⟨by omega, hd, by omega⟩
  have := hx.smallest _ hv (by omega)
  omega

theorem Minimal.eq_of_inter (hx : Minimal U A X) (hy : Minimal U A Y)
    (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (hi : 2 ≤ (X ∩ Y).card) : X = Y := by
  have hle := card_le_card (mul_subset_mul (Subset.refl A) (show X ∩ Y ⊆ X from inter_subset_left))
  have hv : Valid U A (X ∩ Y) :=
    ⟨hi, inter_subset_left.trans hx.sub, by have := hx.ext; omega⟩
  have hk := hx.least _ hv
  have hxy := hx.least _ hy.toValid
  have hyx := hy.least _ hx.toValid
  have := hx.smallest _ hy.toValid hyx
  have := hy.smallest _ hx.toValid hxy
  have he := hx.complement hu ha
  have hs : A * (X ∩ Y) ⊆ (A * X) ∩ (A * Y) :=
    subset_inter (mul_subset_mul (Subset.refl _) inter_subset_left)
      (mul_subset_mul (Subset.refl _) inter_subset_right)
  have := card_le_card hs
  have := card_inter_add_card_union X Y
  have := card_inter_add_card_union (A * X) (A * Y)
  have hu' : Valid U A (X ∪ Y) := by
    refine ⟨hi.trans (card_le_card (inter_subset_left.trans (subset_union_left ..))),
      union_subset hx.sub hy.sub, ?_⟩
    rw [mul_union]
    omega
  have hb := hx.least _ hu'
  rw [mul_union] at hb
  have := hx.smallest _ hv (by omega)
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem Minimal.subgroup_or_sidon (hx : Minimal U A X)
    (hu : IsFiniteSubgroup U) (ha : A ⊆ U) (h1 : 1 ∈ X) : IsFiniteSubgroup X ∨ Sidon U X := by
  by_cases h : Sidon U X
  · exact Or.inr h
  unfold Sidon at h
  push Not at h
  obtain ⟨s, hs, t, ht, hne, hcount⟩ := h
  have he := (hx.shift hu hs).eq_of_inter (hx.shift hu ht) hu ha hcount
  let d := t⁻¹*s
  have hd : d ≠ 1 := by
    intro hh
    exact hne (by rw [← mul_inv_cancel_left t s, show t⁻¹*s = 1 from hh, mul_one])
  have he' : translate d X = X := by
    unfold d
    rw [← translate_trans, he, translate_trans, inv_mul_cancel, translate_one]
  have hdx : d ∈ X := he' ▸ self_mem_translate h1
  have hstab (x : G) (hx' : x ∈ X) : translate x X = X := by
    apply (hx.shift hu (hx.sub hx')).eq_of_inter hx hu ha
    have hx1 : x ∈ translate x X ∩ X := mem_inter.mpr ⟨self_mem_translate h1, hx'⟩
    have hx2 : x*d ∈ translate x X ∩ X := mem_inter.mpr ⟨mem_translate hdx, by
      rw [mul_comm, ← he']; exact mem_translate hx'⟩
    exact one_lt_card.mpr ⟨x, hx1, x*d, hx2, fun he =>
      hd (mul_left_cancel (he.symm.trans (mul_one _).symm))⟩
  refine Or.inl ⟨h1, fun {x y} hx' hy => hstab x hx' ▸ mem_translate (x := x) hy, ?_⟩
  intro x hx'
  have hm := mem_translate_inv.mp (show 1 ∈ translate x X by rwa [hstab x hx'])
  simpa using hm

end TwoAtom

end Directions
