module

public import Directions.Occupancy.HullFive

/-!
# Two rounds of conic concentration
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {S : Finset ℂ} {u L : ℕ}

def locus (S : Finset ℂ) (q : Coeff) := S.filter fun x => eval x q = 0

theorem locus_subset (S : Finset ℂ) (q : Coeff) : locus S q ⊆ S := filter_subset ..

theorem conic_locus {q : Coeff} (hq : q ≠ 0) : OnConic (locus S q) :=
  on_conic.mpr ⟨q,hq,fun _ hx => (mem_filter.mp hx).2⟩

namespace Polygon

variable (a : Polygon S)

include a in
theorem first (hs : 0 < S.card) (h : ∀ q : Coeff, q ≠ 0 → (locus S q).card ≤ u) (L : ℕ) :
    ((S.card-1) * ((S.card-2)*L+2*S.card-(3*L+2*((slopeSet S).card+3))))^2 ≤
      (slopeSet S).card*norm2 L * ((S.card-2)*(2*(S.card-1)+(S.card-2)*u)) := by
  let I := range (S.card-2)
  let O := S.erase (a.v 0)
  have hI : ∀ i ∈ I, i+2 < S.card := by
    intro i hi
    have := mem_range.mp hi
    omega
  have ho : O ⊆ S := erase_subset ..
  have he := a.energy (q := u) (L := L) ho (by simp [O]) hI (by
    intro i hi j hj hn
    obtain ⟨T,ht,hc,hle⟩ := a.three ho (hI _ hi) (hI _ hj) hn L
    obtain ⟨q,hq,hb⟩ := on_conic.mp hc
    apply hle.trans
    refine le_trans (card_le_card ?_) (h q hq)
    exact fun x hx => mem_filter.mpr ⟨ho (ht hx),hb x (by simp [hx])⟩)
  simpa only [O,I,card_range,card_erase_of_mem (a.mem 0 hs)] using he

theorem outside (q : Coeff) :
    let I := (range (S.card-2)).filter fun i => eval (a.v i) q ≠ 0
    S.card-(locus S q).card-2 ≤ I.card ∧ I.card ≤ S.card-(locus S q).card := by
  intro I
  have hs : I ⊆ range S.card := (filter_subset ..).trans (range_mono (by omega))
  have hc : (I.image a.v).card = I.card := card_image_of_injOn (a.inject.mono hs)
  have hi : I.image a.v ⊆ S \ locus S q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨a.mem i (mem_range.mp (hs hi)),fun h =>
      (mem_filter.mp hi).2 (mem_filter.mp h).2⟩
  have hu := card_le_card hi
  rw [hc,card_sdiff_of_subset (locus_subset S q)] at hu
  have hl : (range (S.card-2)).image a.v ⊆ I.image a.v ∪ locus S q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases h : eval (a.v i) q = 0
    · have := mem_range.mp hi
      exact mem_union_right _ (mem_filter.mpr ⟨a.mem _ (by omega),h⟩)
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩ : i ∈ I))
  have ht := (card_le_card hl).trans (card_union_le ..)
  rw [hc,card_image_of_injOn (a.inject.mono
    (show ↑(range (S.card-2)) ⊆ (↑(range S.card) : Set ℕ) from
      coe_subset.mpr (range_mono (by omega)))),card_range] at ht
  omega

include a in
theorem second (q : Coeff) (L : ℕ) :
    let k := (locus S q).card
    ((k-1)*((S.card-k-2)*L+2*S.card-(3*L+2*((slopeSet S).card+3))))^2 ≤
      (slopeSet S).card*norm2 L * ((S.card-k)*(2*k+(S.card-k)*4)) := by
  intro k
  let I := (range (S.card-2)).filter fun i => eval (a.v i) q ≠ 0
  let O := (locus S q).erase (a.v 0)
  have hI : ∀ i ∈ I, i+2 < S.card := by
    intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have h₁ : O ⊆ locus S q := erase_subset ..
  have ho := h₁.trans (locus_subset ..)
  have he := a.energy (q := 4) (L := L) ho (by simp [O]) hI (by
    intro i hi j hj hn
    obtain ⟨T,ht,hc,hle⟩ := a.three ho (hI _ hi) (hI _ hj) hn L
    apply hle.trans
    refine limit (a.gen.mono (locus_subset S q)) (fun _ hx => (mem_filter.mp hx).2)
      (ht.trans h₁) ?_ (mem_filter.mp hi).2
    obtain ⟨b,hb,h⟩ := on_conic.mp hc
    refine on_conic.mpr ⟨b,hb,fun x hx => h x ?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_insert_self ..
    simp [hx])
  have hu : O.card ≤ k := card_le_card h₁
  have hl : k-1 ≤ O.card := by
    unfold O k
    by_cases h : a.v 0 ∈ locus S q
    · rw [card_erase_of_mem h]
    rw [erase_eq_of_notMem h]
    omega
  have ⟨ht,ht'⟩ : S.card-k-2 ≤ I.card ∧ I.card ≤ S.card-k := a.outside q
  refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul hl
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right L ht) _) _)) _) ?_
  exact he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ht'
    (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_right _ ht'))))

end Polygon

end Corners

end Directions
