module

public import Directions.Occupancy.Cosets

/-!
# A one-atom lemma for the small product argument

A self-contained version of the isoperimetric argument. Work inside an
arbitrary subgroup U, which need not be finite. Among finite nonempty X
with AX a proper subset of U, an atom first minimizes |AX| - |X| and then
minimizes |X|. Distinct atoms are disjoint. Translating an atom to contain
the identity thus yields a finite subgroup.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Atom

variable {G : Type*} [CommGroup G] [DecidableEq G]
variable {U : Subgroup G} {A X Y V : Finset G} {g : G}

structure Admissible (U : Subgroup G) (A X : Finset G) : Prop where
  ne : X.Nonempty
  sub : ∀ x ∈ X, x ∈ U
  gap : ∃ y ∈ U, y ∉ A * X

structure Minimal (U : Subgroup G) (A X : Finset G) : Prop extends Admissible U A X where
  least : ∀ Y, Admissible U A Y → (A * X).card + Y.card ≤ (A * Y).card + X.card
  smallest : ∀ Y, Admissible U A Y → (A * Y).card + X.card ≤ (A * X).card + Y.card →
    X.card ≤ Y.card

theorem exists_minimal (h1 : 1 ∈ A) (had : Admissible U A X) : ∃ Y, Minimal U A Y := by
  classical
  let B (k : ℕ) := ∃ S, Admissible U A S ∧ (A * S).card - S.card = k
  have he : ∃ k, B k := ⟨_, X, had, rfl⟩
  let C (n : ℕ) := ∃ S, Admissible U A S ∧ (A * S).card - S.card = Nat.find he ∧ S.card = n
  have he' : ∃ n, C n := by
    obtain ⟨S, hS, hd⟩ := Nat.find_spec he
    exact ⟨_, S, hS, hd, rfl⟩
  obtain ⟨Y, hY, hd, hc⟩ := Nat.find_spec he'
  have hYle := card_le_card (subset_mul_right Y h1)
  have hl : ∀ S, Admissible U A S → (A * Y).card + S.card ≤ (A * S).card + Y.card := by
    intro S hS
    have hle := card_le_card (subset_mul_right S h1)
    have := Nat.find_min' he (show B ((A * S).card - S.card) from ⟨_, hS, rfl⟩)
    omega
  refine ⟨Y, hY, hl, ?_⟩
  intro S hS hle
  rw [hc]
  exact Nat.find_min' he' (show C S.card from ⟨S, hS, by have := hl S hS; omega, rfl⟩)

theorem Minimal.translate (hx : Minimal U A X) (hg : g ∈ U) :
    Minimal U A (Directions.translate g X) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hx.ne
    exact ⟨_, mem_translate hx⟩
  · intro y hy
    obtain ⟨x, hx', rfl⟩ := mem_translate_iff.mp hy
    exact U.mul_mem hg (hx.sub _ hx')
  · obtain ⟨y, hy, hn⟩ := hx.gap
    exact ⟨_, U.mul_mem hg hy, by rwa [mul_translate, mem_translate_self]⟩
  · simp only [mul_translate, card_translate]
    exact hx.least
  · simp only [mul_translate, card_translate]
    exact hx.smallest

theorem Admissible.inter (hx : Admissible U A X) (hi : (X ∩ Y).Nonempty) :
    Admissible U A (X ∩ Y) := by
  obtain ⟨y, hy, hn⟩ := hx.gap
  exact ⟨hi, fun x h => hx.sub x (mem_inter.mp h).1,
    y, hy, fun hm => hn (mul_subset_mul (Subset.refl _) inter_subset_left hm)⟩

theorem Minimal.union_bound (hx : Minimal U A X) (hy : Minimal U A Y)
    (hi : (X ∩ Y).Nonempty) :
    (A * (X ∪ Y)).card + X.card ≤ (A * X).card + (X ∪ Y).card := by
  have hle := hx.least _ (hx.toAdmissible.inter hi)
  have hle' := hy.least _ hx.toAdmissible
  have hs : A * (X ∩ Y) ⊆ (A * X) ∩ (A * Y) :=
    subset_inter (mul_subset_mul (Subset.refl _) inter_subset_left)
      (mul_subset_mul (Subset.refl _) inter_subset_right)
  have := card_le_card hs
  have := card_inter_add_card_union X Y
  have := card_inter_add_card_union (A * X) (A * Y)
  rw [mul_union]
  omega

theorem prod_sub (ha : ∀ a ∈ A, a ∈ U) (hx : ∀ x ∈ X, x ∈ U) :
    ∀ y ∈ A * X, y ∈ U := by
  intro y hy
  obtain ⟨a, ha', x, hx', rfl⟩ := mem_mul.mp hy
  exact U.mul_mem (ha _ ha') (hx _ hx')

/-- If V is the whole ambient group, the inverse of the complement of AX
is a competing fragment. In particular this complement cannot be small. -/
theorem Minimal.complement_bound (hx : Minimal U A X) (ha : ∀ a ∈ A, a ∈ U)
    (hv : ∀ v, v ∈ V ↔ v ∈ U) :
    (A * X).card + X.card ≤ V.card := by
  let D := V \ (A * X)
  have hsub : A * X ⊆ V := fun _ he => (hv _).mpr (prod_sub ha hx.sub _ he)
  have hd : ∀ d ∈ D⁻¹, d ∈ U := by
    intro d hd'
    obtain ⟨y, hy, rfl⟩ := mem_inv.mp hd'
    exact U.inv_mem ((hv _).mp (mem_sdiff.mp hy).1)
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
  have hle : A * D⁻¹ ∪ X⁻¹ ⊆ V := by
    apply union_subset
    · exact fun _ he => (hv _).mpr (prod_sub ha hd _ he)
    · intro z hz
      obtain ⟨x, hx', rfl⟩ := mem_inv.mp hz
      exact (hv _).mpr (U.inv_mem (hx.sub _ hx'))
  have ht := card_le_card hle
  rw [card_union_of_disjoint hdis, card_inv] at ht
  have had : Admissible U A D⁻¹ := by
    obtain ⟨y, hy, hn⟩ := hx.gap
    obtain ⟨x, hx'⟩ := hx.ne
    have hy' : y ∈ D := mem_sdiff.mpr ⟨(hv _).mpr hy, hn⟩
    exact ⟨⟨_, inv_mem_inv hy'⟩, hd, x⁻¹, U.inv_mem (hx.sub _ hx'),
      fun hm => disjoint_left.mp hdis hm (inv_mem_inv hx')⟩
  have hdc : (D⁻¹).card = V.card - (A * X).card := by
    rw [card_inv]
    exact card_sdiff_of_subset hsub
  have := hx.smallest _ had (by omega)
  have := card_le_card hsub
  omega

theorem Minimal.same_size (hx : Minimal U A X) (hy : Minimal U A Y) : X.card = Y.card :=
  Nat.le_antisymm (hx.smallest _ hy.toAdmissible (hy.least _ hx.toAdmissible))
    (hy.smallest _ hx.toAdmissible (hx.least _ hy.toAdmissible))

theorem Minimal.union_admissible (hx : Minimal U A X) (hy : Minimal U A Y)
    (ha : ∀ a ∈ A, a ∈ U) (hi : (X ∩ Y).Nonempty) :
    Admissible U A (X ∪ Y) := by
  have hs : ∀ x ∈ X ∪ Y, x ∈ U :=
    fun x he => (mem_union.mp he).elim (hx.sub x) (hy.sub x)
  refine ⟨hx.ne.mono (subset_union_left ..), hs, ?_⟩
  by_contra! hcover
  have hbound := hx.complement_bound (V := A * (X ∪ Y)) ha
    (fun v => ⟨prod_sub ha hs v, hcover v⟩)
  have := hx.union_bound hy hi
  have := hx.same_size hy
  have := card_inter_add_card_union X Y
  have := card_pos.mpr hi
  omega

theorem Minimal.eq_of_meet (hx : Minimal U A X) (hy : Minimal U A Y)
    (ha : ∀ a ∈ A, a ∈ U) (hi : (X ∩ Y).Nonempty) :
    X = Y := by
  have hbig := hx.least _ (hx.union_admissible hy ha hi)
  rw [mul_union] at hbig
  have hs : A * (X ∩ Y) ⊆ (A * X) ∩ (A * Y) :=
    subset_inter (mul_subset_mul (Subset.refl _) inter_subset_left)
      (mul_subset_mul (Subset.refl _) inter_subset_right)
  have := card_le_card hs
  have := card_inter_add_card_union X Y
  have := card_inter_add_card_union (A * X) (A * Y)
  have := hy.least _ hx.toAdmissible
  have := hx.smallest _ (hx.toAdmissible.inter hi) (by omega)
  have := hx.same_size hy
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

theorem Minimal.subgroup (hx : Minimal U A X) (ha : ∀ a ∈ A, a ∈ U) (h1 : 1 ∈ X) :
    IsFiniteSubgroup X := by
  have he : ∀ x ∈ X, Directions.translate x X = X := by
    intro x hx'
    exact (hx.translate (hx.sub x hx')).eq_of_meet hx ha
      ⟨x, mem_inter.mpr ⟨self_mem_translate h1, hx'⟩⟩
  refine ⟨h1, fun {x y} hx' hy => ?_, fun {x} hx' => ?_⟩
  · exact he x hx' ▸ mem_translate (x := x) hy
  · have hm := mem_translate_inv.mp (show 1 ∈ Directions.translate x X by rwa [he x hx'])
    simpa only [mul_one] using hm

theorem subgroup_atom (h1 : 1 ∈ A) (ha : ∀ a ∈ A, a ∈ U)
    (hgap : ∃ v ∈ U, v ∉ A * A) :
    ∃ H : Finset G, IsFiniteSubgroup H ∧ Minimal U A H := by
  obtain ⟨X, hx⟩ := exists_minimal h1 (show Admissible U A A from ⟨⟨_, h1⟩, ha, hgap⟩)
  obtain ⟨x, hx'⟩ := hx.ne
  have hmin := hx.translate (U.inv_mem (hx.sub x hx'))
  exact ⟨_, hmin.subgroup ha (by simpa using mem_translate (x := x⁻¹) hx'), hmin⟩

end Atom

end Directions
