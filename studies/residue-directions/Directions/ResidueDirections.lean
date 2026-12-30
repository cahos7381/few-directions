/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.MarkedSlope
public import Directions.LocalGauge

/-!
# Cross directions between residue classes

This file separates the geometric argument from the one-variable estimate.
The latter is instantiated by the local Hasse derivative theorem.
-/

@[expose] public section
noncomputable section

open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope

open LocalHasse

variable {F ι : Type*} [Field F] {S : Finset ι} {E : Finset F} {V : Gauge F}
  {x y z : ι → F} {k L n : ℕ}

/-- The root-counting input up to degree n. -/
def LocalBound (V : Gauge F) (n k L : ℕ) : Prop :=
  ∀ (A B : Finset F) (H : F[X]), B.Nonempty → 0 < H.natDegree → H.natDegree ≤ n →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → V.ord (a-b) = 0) →
    (∀ t ∈ A, ∃ a ∈ B, V.ge 1 (t-a)) →
    (∀ a ∈ B, ∃ c : F, ∀ t ∈ A, V.ge 1 (t-a) → H.eval t = c) →
    A.card + k ≤ H.natDegree + B.card * (k + L)

/-- Choose one representative per occupied residue class of the projection.
Representatives may be translated together with the nodes. -/
structure Residues (V : Gauge F) (S : Finset ι) (x z : ι → F) : Prop where
  close : ∀ i ∈ S, V.ge 1 (x i - z i)
  separate : ∀ a ∈ S.image z, ∀ b ∈ S.image z, a ≠ b → V.ord (a-b) = 0

theorem Residues.eq_of_close (hr : Residues V S x z) {a : F} (ha : a ∈ S.image z)
    {i : ι} (hi : i ∈ S) (he : V.ge 1 (x i - a)) : z i = a := by
  have hd := V.ge_sub he (hr.close i hi)
  rw [sub_sub_sub_cancel_left] at hd
  by_contra hne
  have hb := V.le_ord hd (sub_ne_zero.mpr hne)
  rw [hr.separate _ (mem_image_of_mem z hi) a ha hne] at hb
  omega

theorem positive_degree {H : F[X]} (h : ∀ i ∈ S, H.eval (x i) = z i)
    (hr : 1 < (S.image z).card) : 0 < H.natDegree := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  by_contra! hd
  apply hab
  rw [← h i hi,← h j hj,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),eval_C,eval_C]

theorem fiber_price (h : Regular S x y) (hc : Covers S x y z E) {a : F} (ha : a ∈ S.image z) :
    S.card - E.card ≤ (S.filter fun i => z i = a).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  let T := S.filter fun j => ¬ z j = z i
  have ht : T ⊆ S.erase i := by
    intro j hj
    obtain ⟨hu,hv⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨ne_of_apply_ne _ hv,hu⟩
  have hE : T.image (slope x y i) ⊆ E := by
    intro t hmem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
    exact hc _ hi _ (mem_filter.mp hj).1 (Ne.symm (mem_filter.mp hj).2)
  have hb := card_le_card hE
  rw [card_image_of_injOn ((h.unique i hi).mono (coe_subset.mpr ht))] at hb
  have hh := card_filter_add_card_filter_not (s:=S) (fun j => z j = z i)
  unfold T at hb
  omega

theorem count_fibers (h : Regular S x y) (hc : Covers S x y z E) :
    (S.image z).card * (S.card - E.card) ≤ S.card := by
  calc
    _ = ∑ _a ∈ S.image z, (S.card - E.card) := by simp
    _ ≤ ∑ a ∈ S.image z, (S.filter fun i => z i = a).card :=
      sum_le_sum fun _ ha => fiber_price h hc ha
    _ = S.card := (card_eq_sum_card_image z S).symm

theorem cross_linear (hb : LocalBound V n k L) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : 1 < (S.image z).card) :
    S.card + k ≤ E.card + (S.image z).card * (k + L) := by
  by_cases hq : S.card ≤ E.card
  · exact Nat.add_le_add hq ((Nat.le_add_right k L).trans (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨H,hH,hz⟩ := interpolate h hc
  have hu : ∀ t ∈ S.image x, ∃ a ∈ S.image z, V.ge 1 (t-a) := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨z i,mem_image_of_mem _ hi,hr.close _ hi⟩
  have hw : ∀ a ∈ S.image z, ∃ c : F, ∀ t ∈ S.image x, V.ge 1 (t-a) → H.eval t = c := by
    intro a ha
    refine ⟨a,?_⟩
    intro t ht he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (hz i hi).trans (hr.eq_of_close ha hi he)
  have hs := hb _ _ H (card_pos.mp (by omega : 0 < (S.image z).card))
    (positive_degree hz hm) (by omega) hr.separate hu hw
  rw [card_image_of_injOn h.sep] at hs
  exact hs.trans (Nat.add_le_add_right hH _)

/-- Multiplying the two independent estimates removes the number of classes. -/
theorem cross_uniform (hb : LocalBound V n k L) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : 1 < (S.image z).card) :
    (S.card - E.card) * (S.card + k - E.card) ≤ S.card * (k + L) := by
  have h₁ := cross_linear hb hn h hc hr hm
  have h₂ := count_fibers h hc
  calc
    _ ≤ (S.card - E.card) * ((S.image z).card * (k + L)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (S.image z).card * (S.card - E.card) * (k + L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₂

theorem cross_two (hb : LocalBound V n k L) (hn : S.card ≤ n) (h : Regular S x y)
    (hc : Covers S x y z E) (hr : Residues V S x z) (hm : (S.image z).card = 2) :
    S.card ≤ E.card + (k + 2 * L) := by
  have hu := cross_linear hb hn h hc hr (by omega)
  rw [hm] at hu
  omega

end Directions.MarkedSlope
