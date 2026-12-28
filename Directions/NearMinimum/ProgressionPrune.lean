module

public import Directions.NearMinimum.ProgressionNeighborhood

/-!
# Recovering a large set with a genuinely small difference set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Progressions

open Dilations
open scoped Classical Pointwise

variable {P X Y D U A S B : Finset ℂ} {x y z w p q u v t : ℂ}
    {n r k c m L N K M T H W R C F G : ℕ} {i j : ℂ × ℂ}

def missing (X D : Finset ℂ) (x : ℂ) := X.filter fun z => x-z ∉ D

def core (X D : Finset ℂ) := X.filter fun x => 4*(missing X D x).card ≤ X.card

theorem bad_count (X D : Finset ℂ) :
    ∑ x ∈ X, (missing X D x).card = (bad X D).card := by
  simp only [bad,missing,card_as_sum,sum_product]

theorem core_size (hb : 8*(bad X D).card ≤ X.card^2) : X.card ≤ 2*(core X D).card := by
  rcases Nat.eq_zero_or_pos X.card with hn|hn
  · omega
  have hs : (X \ core X D).card*X.card ≤ 4*(bad X D).card := by
    rw [←bad_count]
    apply le_trans _ (Nat.mul_le_mul_left 4 (sum_le_sum_of_subset (sdiff_subset :
      X \ core X D ⊆ X)))
    rw [mul_sum,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun he => hne (mem_filter.mpr ⟨hx,he⟩)
  have ht := card_sdiff_add_card_eq_card (show core X D ⊆ X from filter_subset ..)
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [hs,hb,congrArg (· * X.card) ht]

theorem core_overlap (hx : x ∈ core X D) (hy : y ∈ core X D) :
    X.card ≤ 2*freq (D ×ˢ D) minus (x-y) := by
  let S := missing X D x ∪ missing X D y
  have h : (X \ S).card ≤ freq (D ×ˢ D) minus (x-y) := by
    apply card_le_card_of_injOn (fun z => (x-z,y-z))
    · intro z hz
      obtain ⟨hz,hne⟩ := mem_sdiff.mp hz
      have hu : x-z ∈ D := by
        by_contra ha
        exact hne (mem_union_left _ (mem_filter.mpr ⟨hz,ha⟩))
      have hv : y-z ∈ D := by
        by_contra ha
        exact hne (mem_union_right _ (mem_filter.mpr ⟨hz,ha⟩))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,sub_sub_sub_cancel_right ..⟩
    exact fun _ _ _ _ he => sub_right_inj.mp (Prod.mk.inj he).1
  have hs : S ⊆ X := union_subset (filter_subset ..) (filter_subset ..)
  have h' : S.card ≤ (missing X D x).card+(missing X D y).card := card_union_le ..
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  have ht := card_sdiff_add_card_eq_card hs
  omega

theorem core_diff (X D : Finset ℂ) : (core X D-core X D).card * X.card ≤ 2*D.card^2 := by
  rw [sq,←card_product D D]
  apply count (f:=minus)
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  exact core_overlap hx hy

end Progressions

end Directions
