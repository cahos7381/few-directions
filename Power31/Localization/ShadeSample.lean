/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeSlots

/-!
# A counting form of random thinning
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


/-- Prescribe the membership of every point of A in a sample. -/
def force (A X Q : Finset ℂ) := (Q \ A) ∪ (A ∩ X)

theorem force_sub (hA : A ⊆ P) (hQ : Q ⊆ P) : force A X Q ⊆ P :=
  union_subset (sdiff_subset.trans hQ) (inter_subset_left.trans hA)

theorem force_inter (X Q : Finset ℂ) (h : T ⊆ A) : T ∩ force A X Q = T ∩ X := by
  ext x
  simp only [force,mem_inter,mem_union,mem_sdiff]
  exact ⟨fun ⟨ht,h'⟩ => ⟨ht,h'.elim (fun hg => (hg.2 (h ht)).elim) And.right⟩,
    fun ⟨ht,hx⟩ => ⟨ht,Or.inr ⟨h ht,hx⟩⟩⟩

theorem force_injective (h : force A X Q = force A X T) (h' : Q ∩ A = T ∩ A) :
    Q = T := by
  ext x
  by_cases hx : x ∈ A
  · simpa only [mem_inter,hx,and_true] using (show x ∈ Q ∩ A ↔ x ∈ T ∩ A by rw [h'])
  simpa only [force,mem_union,mem_sdiff,mem_inter,hx,not_false_eq_true,and_true,
    false_and,or_false] using (show x ∈ force A X Q ↔ x ∈ force A X T by rw [h])

theorem force_bound (X : Finset ℂ) (hA : A ⊆ P) (hJ : A.card ≤ 2*J)
    (f : Finset ℂ → ℕ) :
    ∑ Q ∈ P.powerset, f (force A X Q) ≤ 2^(2*J)*∑ Q ∈ P.powerset, f Q := by
  have hm (Q) (hQ : Q ∈ P.powerset) : force A X Q ∈ P.powerset :=
    mem_powerset.mpr (force_sub hA (mem_powerset.mp hQ))
  rw [←sum_fiberwise_of_maps_to hm (fun Q => f (force A X Q)),mul_sum]
  apply sum_le_sum
  intro Q _
  have hc : (P.powerset.filter fun T => force A X T = Q).card ≤ A.powerset.card := by
    apply card_le_card_of_injOn (fun T => T ∩ A)
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    intro T hT U hU he
    exact force_injective ((mem_filter.mp hT).2.trans (mem_filter.mp hU).2.symm) he
  rw [card_powerset] at hc
  calc
    _ = ∑ _T ∈ P.powerset.filter (fun T => force A X T = Q), f Q :=
      sum_congr rfl fun T hT => congrArg f (mem_filter.mp hT).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_right (by decide) hJ))

def seen (Q X : Finset ℂ) (J : ℕ) := ink Q X J ×ˢ ink Q X J

theorem missing_bound (h : E ⊆ A₁ ×ˢ A₂) (ha : A₁.card ≤ J) (hb : A₂.card ≤ J)
    (h₁ : (A₁ \ X).card ≤ 10051) (h₂ : (A₂ \ X).card ≤ 10051) :
    E.card ≤ 20102*J+(E ∩ X ×ˢ X).card := by
  have hs : E ⊆ (A₁ \ X) ×ˢ A₂ ∪ A₁ ×ˢ (A₂ \ X) ∪ (E ∩ X ×ˢ X) := by
    intro e he
    obtain ⟨hp,hq⟩ := mem_product.mp (h he)
    by_cases hx : e.1 ∈ X
    · by_cases hy : e.2 ∈ X
      · exact mem_union_right _ (mem_inter.mpr ⟨he,mem_product.mpr ⟨hx,hy⟩⟩)
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hp,mem_sdiff.mpr ⟨hq,hy⟩⟩))
    exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hp,hx⟩,hq⟩))
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply (card_union_le ..).trans
  rw [card_product,card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul h₁ hb) (Nat.mul_le_mul ha h₂)).trans_eq (by ring)

end Directions.BandGap.Lift.Shelves
