/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichCommon

/-!
# A large subset with few noncommutative quotients
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {N K L M C B n r t s : ℕ}

open Dilations

namespace Quotients

variable {G : Type*} [Group G] {X Y D S U A F H : Finset G} {x y z u v : G} {i : G × G}

def missing (X D : Finset G) (x : G) := X.filter fun z => x/z ∉ D

def core (X D : Finset G) := X.filter fun x => 4*(missing X D x).card ≤ X.card

theorem bad_count (X D : Finset G) :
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
    X.card ≤ 2*freq (D ×ˢ D) quotient (x/y) := by
  let S := missing X D x ∪ missing X D y
  have h : (X \ S).card ≤ freq (D ×ˢ D) quotient (x/y) := by
    apply card_le_card_of_injOn (fun z => (x/z,y/z))
    · intro z hz
      obtain ⟨hz,hne⟩ := mem_sdiff.mp hz
      have hu : x/z ∈ D := by
        by_contra ha
        exact hne (mem_union_left _ (mem_filter.mpr ⟨hz,ha⟩))
      have hv : y/z ∈ D := by
        by_contra ha
        exact hne (mem_union_right _ (mem_filter.mpr ⟨hz,ha⟩))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,div_div_div_cancel_right ..⟩
    exact fun _ _ _ _ he => div_right_inj.mp (Prod.mk.inj he).1
  have hs : S ⊆ X := union_subset (filter_subset ..) (filter_subset ..)
  have h' : S.card ≤ (missing X D x).card+(missing X D y).card := card_union_le ..
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  have ht := card_sdiff_add_card_eq_card hs
  omega

theorem core_diff (X D : Finset G) : (core X D/core X D).card * X.card ≤ 2*D.card^2 := by
  rw [sq,←card_product D D]
  apply count (f:=quotient)
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hu
  exact core_overlap hx hy


/-- A dense graph with few ordered quotients contains a large vertex
subset with few quotients across all pairs. -/
theorem extract (hn : 0<X.card) (he : X.card^2 ≤ K*∑ x ∈ X, (nbr X S x).card)
    (ht : S.card ≤ K*X.card) :
    ∃ Y ⊆ X, X.card ≤ 4*K*Y.card ∧ (Y/Y).card ≤ 4096*K^10*Y.card := by
  obtain ⟨U,hu,ht',D,hd,hb⟩ := sample hn he ht
  have h₀ : 0<U.card := Nat.pos_of_mul_pos_left (hn.trans_le ht')
  have hs := core_size hb
  refine ⟨core U D,(show core U D ⊆ U from filter_subset ..).trans hu,?_,?_⟩
  · linarith only [ht',Nat.mul_le_mul_left K hs]
  have h₁ : D.card ≤ 16*K^4*(2*K*U.card) :=
    hd.trans (Nat.mul_le_mul_left _ ht')
  apply Nat.le_of_mul_le_mul_right _ h₀
  apply (core_diff U D).trans
  linarith only [Nat.pow_le_pow_left h₁ 2,Nat.mul_le_mul_left (K^10*U.card) hs]

end Quotients

end Directions.BandGap.Lift.Rich
