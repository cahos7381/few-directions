module

public import Directions.Occupancy.PairGrid

/-!
# Each excess sample gives two ordered pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Blocks

variable {α β γ ι : Type*} [DecidableEq α] [DecidableEq β]
variable {B : Finset α} {f : α → β}

theorem many_ordered (f : α → β) (T : Finset α) :
    2*T.card ≤ 2*(T.image f).card + (pairs f T).card := by
  have hs : Set.MapsTo f ↑T ↑(T.image f) := fun _ h => mem_image_of_mem _ h
  have hp : Set.MapsTo (fun p : α × α => f p.1) ↑(pairs f T) ↑(T.image f) :=
    fun _ h => mem_image_of_mem _ (mem_pairs.mp h).1.1
  rw [card_eq_sum_card_fiberwise hs,card_eq_sum_card_fiberwise hp,mul_sum,
    mul_comm 2 (T.image f).card,←smul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro b _
  let C := T.filter fun x => f x = b
  have he : C.offDiag ⊆ (pairs f T).filter fun p => f p.1 = b := by
    intro p hp
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨⟨hx,hy⟩,hy'.trans hx'.symm,hn⟩,hx'⟩
  apply le_trans _ (Nat.add_le_add_left (card_le_card he) 2)
  change 2*C.card ≤ 2+C.offDiag.card
  rw [offDiag_card]
  by_cases h : C.card ≤ 1
  · omega
  have h' := Nat.mul_le_mul_left (C.card-1) (show 2 ≤ C.card by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h'
  omega

theorem pack_twice {M : ℕ} {I : Finset ι} {S : ι → Finset α} {s : ℕ} {short : α → γ} {C : Finset γ}
    (hc : ∀ x ∈ B, short x ∈ C)
    (hi : ∀ x ∈ B, ∀ y ∈ B, f x = f y → short x = short y → x = y)
    (hsub : ∀ i ∈ I, S i ⊆ B)
    (hsize : ∀ i ∈ I, ((S i).image f).card + s ≤ (S i).card)
    (hpair : ∀ p q, p ≠ q → (I.filter fun i => p ∈ S i ∧ q ∈ S i).card ≤ M) :
    I.card * s * 2 ≤ B.card * C.card * M := by
  have hm (i : ι) (h : i ∈ I) : pairs f (S i) ⊆ pairs f B := by
    intro p hp
    obtain ⟨⟨hx, hy⟩, hr⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨⟨hsub i h hx, hsub i h hy⟩, hr⟩
  calc
    _ ≤ ∑ i ∈ I, (pairs f (S i)).card := by
      rw [mul_assoc,← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun i h => ?_
      have := hsize i h
      have := many_ordered f (S i)
      omega
    _ ≤ (pairs f B).card * M := by
      rw [Incidence.count_both _ _ _ hm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      refine le_trans (card_le_card ?_) (hpair p.1 p.2 (mem_pairs.mp hp).2.2)
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_pairs.mp (mem_filter.mp hi).2).1⟩
    _ ≤ _ := Nat.mul_le_mul_right _ (pairs_upper hc hi)

end Blocks

end Directions
