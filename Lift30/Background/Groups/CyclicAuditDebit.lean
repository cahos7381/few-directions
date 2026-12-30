module

public import Lift30.Background.Groups.CyclicAuditRotate

/-!
# The number of repeated direction labels can only increase on adding vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

theorem step (hi : i<N) (hA : A⊆range N) (ha : i∉A) :
    (labels N (insert i A)).card+A.card.choose 2+(addAt N i A∩labels N A).card=
      (labels N A).card+(insert i A).card.choose 2 := by
  have he := card_inter_add_card_union (addAt N i A) (labels N A)
  rw [union_comm,addAt_size hi hA] at he
  rw [label_step ha,card_insert_of_notMem ha,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1=2 by rfl]
  omega

theorem monotone_aux (hA : A⊆range N) (hB : B⊆range N) :
    (labels N (A∪B)).card+A.card.choose 2≤(labels N A).card+(A∪B).card.choose 2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    obtain ⟨hh,hb⟩ := insert_subset_iff.mp hB
    specialize ih hb
    rw [union_insert]
    by_cases h : i∈A∪B
    · rwa [insert_eq_of_mem h]
    have := step (mem_range.mp hh) (union_subset hA hb) h
    omega

theorem monotone (h : A⊆B) (hs : B⊆range N) :
    (labels N B).card+A.card.choose 2≤(labels N A).card+B.card.choose 2 := by
  simpa only [union_eq_right.mpr h] using monotone_aux (h.trans hs) hs

theorem fee_le (h : Represents u A) (hs : A⊆range N) (b : ℕ) : fee N b u≤A.card := by
  rw [fee]
  split
  · exact Nat.zero_le _
  rename_i hn
  split
  · apply card_pos.mpr
    by_contra! hh
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [(h i).not.mpr (by simp [hh])]
  exact (pop_eq h hs).le

end Turn.Mask

end Directions
