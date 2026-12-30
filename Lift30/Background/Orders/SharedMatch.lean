module

public import Lift30.Background.Orders.SharedFold

/-!
# A linear bound on the number of points lacking a reflected counterpart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

def unmatched (P Q : Finset ℂ) := (P ∪ negs Q).card - P.card

theorem unmatched_eq (P Q : Finset ℂ) : unmatched P Q + (P ∩ negs Q).card = Q.card := by
  have hs := card_union_add_card_inter P (negs Q)
  rw [negs_size] at hs
  have : P.card ≤ (P ∪ negs Q).card := card_le_card subset_union_left
  unfold unmatched
  omega

theorem Near.fold_info (a : Near P Q A B n D C₀) (hp : p ∈ folded P Q A B) :
    p ≠ 0 ∧ ‖p‖ ≠ 1 := by
  rcases mem_union.mp hp with hp|hp
  · exact (a.side_info hp).2
  simpa only [neg_ne_zero,norm_neg] using (a.swap.side_info (mem_negs.mp hp)).2

theorem Near.cover_fold (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    n + unmatched P Q ≤ (A ∪ negs B).card + D ∧ (A ∪ negs B).card ≤ h := by
  have hs : P ∪ negs Q ⊆ insert 0 ((A ∪ negs B) ∪ folded P Q A B) := by
    intro x hx
    by_cases hz : x = 0
    · exact mem_insert.mpr (.inl hz)
    apply mem_insert_of_mem
    rw [mem_union,mem_union,mem_negs,folded,mem_union,mem_negs,side,side,
      mem_erase,mem_erase,mem_sdiff,mem_sdiff]
    rw [mem_union,mem_negs] at hx
    have := neg_ne_zero.mpr hz
    tauto
  have hs' := (card_le_card hs).trans (card_insert_le ..)
  have hu := card_union_le (A ∪ negs B) (folded P Q A B)
  rw [a.fold_card l hh] at hu
  have := a.size
  have := a.two
  have hl := card_le_card (union_subset l.roots l.negative)
  rw [card_roots l.pos] at hl
  have he : P.card ≤ (P ∪ negs Q).card := card_le_card subset_union_left
  unfold unmatched
  exact ⟨by omega,hl⟩

theorem Near.big_sides (a : Near P Q A B n D C₀) (l : Layers A B h u v) (hh : Odd h) :
    n ≤ A.card+D ∧ n ≤ B.card+D := by
  have he := a.fold_card l hh
  have ht : (side P A).card ≤ (folded P Q A B).card := card_le_card subset_union_left
  have hu : (negs (side Q B)).card ≤ (folded P Q A B).card := card_le_card subset_union_right
  rw [negs_size] at hu
  have hf := card_sdiff_add_card_eq_card a.left
  have hg := card_sdiff_add_card_eq_card a.swap.left
  have := a.size
  have := a.size'
  have := a.two
  rw [side,card_erase_eq_ite] at ht hu
  split at ht <;> split at hu <;> omega

theorem Near.charge_fold (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h)
    (hp : p ∈ folded P Q A B) :
    n + (if p ∈ doublets P Q A B then unmatched P Q else 0) ≤
      (domain P Q A B p).card + D := by
  split
  · rename_i hd
    obtain ⟨hx,hy⟩ := mem_inter.mp hd
    have h₁ := (a.side_info hx).1
    have h₂ := (a.swap.side_info (mem_negs.mp hy)).1
    have hs : negs (A ∪ negs B) ⊆ domain P Q A B p := by
      intro x hx
      rw [mem_negs,mem_union,mem_negs,neg_neg] at hx
      rw [domain_mem]
      tauto
    have := a.cover_fold l hh
    have := card_le_card hs
    rw [negs_size] at this
    omega
  have := a.big_sides l hh
  rcases mem_union.mp hp with hp|hp
  · have hs : B ⊆ domain P Q A B p :=
      fun _ hx => domain_mem.mpr (.inl (.inl ⟨(a.side_info hp).1,hx⟩))
    have := card_le_card hs
    omega
  have hs : negs A ⊆ domain P Q A B p :=
    fun _ hx => domain_mem.mpr (.inr (.inr ⟨(a.swap.side_info (mem_negs.mp hp)).1,mem_negs.mp hx⟩))
  have := card_le_card hs
  rw [negs_size] at this
  omega

theorem Near.mirror_budget (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    h + (doublets P Q A B).card * unmatched P Q + 9*(D-1) + (D*n - (crossCodes P Q).card)
      ≤ n+29*(D-1)^2 := by
  have hs := a.raw_lower l (a.fold_inj l hh) (a.fold_card l hh) (fun _ hp => a.fold_info hp)
  have hf : (folded P Q A B).filter (· ∈ doublets P Q A B) = doublets P Q A B := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => mem_union_left _ (mem_inter.mp h).1
  have hb := sum_le_sum (s := folded P Q A B) (fun _ hp => a.charge_fold l hh hp)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,hf,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,a.fold_card l hh] at hb
  have he : D-1+1 = D := by have := a.two;omega
  have ht := Nat.sub_add_cancel a.limit
  unfold price at hs
  linarith only [hs,hb,ht,congrArg (· * n) he,congrArg ((D-1) * ·) he]



theorem Near.matching (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    (D-1) * unmatched P Q + 8*(D-1) + (D*n - (crossCodes P Q).card) ≤ 29*(D-1)^2+1 ∧
      n + 7 ≤ (P ∩ negs Q).card + 29*(D-1) := by
  have h₁ := a.mirror_budget l hh
  have h₂ := a.cover_fold l hh
  have h₃ := a.fold_pairs l hh
  have h₄ := card_sdiff_add_card_eq_card a.main.sub
  have h₅ := a.near
  have h₆ := a.two
  have h₇ : D-1 ≤ (doublets P Q A B).card+1 := by split at h₃ <;> omega
  have ht := Nat.mul_le_mul_right (unmatched P Q) h₇
  rw [Nat.add_mul,one_mul] at ht
  have hb : (D-1) * unmatched P Q + 8*(D-1) + (D*n - (crossCodes P Q).card) ≤
      29*(D-1)^2+1 := by omega
  refine ⟨hb,?_⟩
  have hc : (D-1)*(unmatched P Q+7) ≤ (D-1)*(29*(D-1)) := by
    linarith only [hb,show 1 ≤ D-1 by omega, Nat.zero_le (D*n - (crossCodes P Q).card)]
  have := Nat.le_of_mul_le_mul_left hc (show 0 < D-1 by omega)
  have := unmatched_eq P Q
  have := a.size'
  omega

end Duo

end Directions
