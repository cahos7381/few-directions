module

public import Lift30.Background.Structure.MirrorArc

/-!
# Counting odd-order reflection errors without doubling the order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim Directions.Torsion Chord

variable {P Q A B I U : Finset ℂ} {p q x y u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

theorem Near.negative_domain (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (hp : p ∈ folded P Q A B) :
    domain P Q A B p ⊆ layer h (-1) := by
  have hd : -p ∉ P ∧ p ∉ Q := by
    rcases mem_union.mp hp with hp|hp
    · exact a.distinct l hh hp
    have h := a.swap.distinct l.swap hh (mem_negs.mp hp)
    rw [neg_neg] at h
    exact h.symm
  intro x hx
  rcases domain_mem.mp hx with (hx|hx)|(hx|hx)
  · exact l.swap.left hx.2
  · exact (hd.2 hx.1).elim
  · exact (hd.1 hx.1).elim
  exact mem_image.mpr ⟨-x,l.roots hx.2,by rw [neg_one_mul,neg_neg]⟩

theorem Near.odd_price (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) : price P Q A B (folded P Q A B) h ≤
      (crossCodes P Q).card + 6*(D-1)^2 := by
  let J := folded P Q A B
  have f (p) (hp : p ∈ J) : Arc (domain P Q A B p) h :=
    ⟨l.pos,-1,by norm_num,a.negative_domain l hh hp⟩
  have z (p) (hp : p ∈ J) := a.fold_info hp
  have hb := allowance (domain P Q A B) 2 4 6 (a.fold_inj l hh)
    (fun p hp => (f p hp).odd_loss hh (z p hp).1 (z p hp).2)
    (fun p hp => (f p hp).odd_old l.old hh (z p hp).1 (z p hp).2)
    (fun p hp q hq => (f p hp).odd_matches (f q hq) hh (z p hp).1 (z p hp).2
      (z q hq).1 (z q hq).2)
  have hs : crossCodes A B ∪ J.biUnion (fun p => (domain P Q A B p).image (fan p)) ⊆
      crossCodes P Q := by
    refine union_subset (part a.left a.swap.left) ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact a.seen (z p hp).2 hx
  rw [l.length,a.fold_card l hh] at hb
  have hc := card_le_card hs
  unfold price
  unfold J at hc
  omega


theorem Near.single_charge (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (hp : p ∈ folded P Q A B) (hd : p ∉ doublets P Q A B) :
    n+1 ≤ (domain P Q A B p).card + D := by
  have he := a.fold_card l hh
  have hf := card_sdiff_add_card_eq_card a.left
  have hg := card_sdiff_add_card_eq_card a.swap.left
  have := a.size
  have := a.size'
  have := a.two
  rcases mem_union.mp hp with ha|hb
  · have hne : p ∉ negs (side Q B) := fun h => hd (mem_inter.mpr ⟨ha,h⟩)
    have hi : insert p (negs (side Q B)) ⊆ folded P Q A B :=
      insert_subset hp subset_union_right
    have ht := card_le_card hi
    rw [card_insert_of_notMem hne,negs_size,side,card_erase_eq_ite] at ht
    have hs : B ⊆ domain P Q A B p :=
      fun _ hx => domain_mem.mpr (.inl (.inl ⟨(a.side_info ha).1,hx⟩))
    have := card_le_card hs
    split at ht <;> omega
  have hne : p ∉ side P A := fun h => hd (mem_inter.mpr ⟨h,hb⟩)
  have hi : insert p (side P A) ⊆ folded P Q A B := insert_subset hp subset_union_left
  have ht := card_le_card hi
  rw [card_insert_of_notMem hne,side,card_erase_eq_ite] at ht
  have hs : negs A ⊆ domain P Q A B p :=
    fun _ hx => domain_mem.mpr (.inr (.inr ⟨(a.swap.side_info (mem_negs.mp hb)).1,mem_negs.mp hx⟩))
  have hu := card_le_card hs
  rw [negs_size] at hu
  split at ht <;> omega

theorem Near.odd_charge (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) (hp : p ∈ folded P Q A B) :
    n + (if p ∈ doublets P Q A B then unmatched P Q else 0) + 1 ≤
      (domain P Q A B p).card + D + (if p ∈ doublets P Q A B then 1 else 0) := by
  by_cases hd : p ∈ doublets P Q A B
  · have := a.charge_fold l hh hp
    rw [ite_eq_left hd,ite_eq_left hd]
    rw [ite_eq_left hd] at this
    omega
  simpa only [ite_eq_right hd,add_zero] using a.single_charge l hh hp hd

theorem Near.refined_budget (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1))
    (hh : Odd h) :
    let k := D-1
    let d := (doublets P Q A B).card
    h+d*unmatched P Q+(D*n-(crossCodes P Q).card) ≤ n+7*k^2+d := by
  have hs := a.odd_price l hh
  have hf : (folded P Q A B).filter (· ∈ doublets P Q A B) = doublets P Q A B := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => mem_union_left _ (mem_inter.mp h).1
  have hb := sum_le_sum (s := folded P Q A B) (fun _ hp => a.odd_charge l hh hp)
  simp only [sum_add_distrib,←sum_filter,hf,sum_const,smul_eq_mul,a.fold_card l hh] at hb
  have he : D-1+1 = D := by have := a.two;omega
  have ht := Nat.sub_add_cancel a.limit
  unfold price at hs
  dsimp only
  linarith only [hs,hb,ht,congrArg (· * n) he,congrArg ((D-1) * ·) he]


theorem Near.charged (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    let k := D-1
    let d := (doublets P Q A B).card
    let s := (A ∪ negs B).card
    k ≤ d+1 ∧ d ≤ k ∧ s ≤ h ∧
    h-s + (d+1)*unmatched P Q + (D*n-(crossCodes P Q).card) ≤ 7*k^2+D+d := by
  have h₀ := a.refined_budget l hh
  have h₁ := a.cover_fold l hh
  have h₂ := a.fold_pairs l hh
  have h₃ := card_sdiff_add_card_eq_card a.main.sub
  have h₄ := a.near
  have h₅ := a.two
  have hd : doublets P Q A B ⊆ folded P Q A B := inter_subset_left.trans subset_union_left
  have hc := card_le_card hd
  rw [a.fold_card l hh] at hc
  dsimp only at *
  rw [Nat.add_mul,one_mul]
  split at h₂ <;> omega

theorem Near.odd_refined (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h) :
    let k := D-1
    let s := (A ∪ negs B).card
    h-s+k*unmatched P Q+(D*n-(crossCodes P Q).card) ≤ 7*k^2+2*k+1 ∧
      n ≤ (P ∩ negs Q).card + 7*k+2 := by
  obtain ⟨h₁,h₂,_,h₃⟩ := a.charged l hh
  have h₄ := Nat.mul_le_mul_right (unmatched P Q) h₁
  have h₅ := a.two
  have h₆ := unmatched_eq P Q
  have h₇ := a.size'
  refine ⟨by omega,?_⟩
  have he : D-1+1 = D := by omega
  have ht : ((doublets P Q A B).card+1)*unmatched P Q ≤
      ((doublets P Q A B).card+1)*(7*(D-1)+2) := by
    linarith only [h₃,h₁,he,Nat.mul_le_mul_left (D-1) h₁,Nat.zero_le (h-(A ∪ negs B).card),
      Nat.zero_le (D*n-(crossCodes P Q).card)]
  have := Nat.le_of_mul_le_mul_left ht (Nat.succ_pos _)
  omega


theorem Near.full_pairs (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    (doublets P Q A B).card = D-1 := by
  obtain ⟨hz,_,_⟩ := a.full l he
  have h₁ := a.fold_pairs l hh
  rw [ite_eq_left hz] at h₁
  have h₂ := card_sdiff_add_card_eq_card a.main.sub
  have := a.main.bound
  have := a.two
  omega

theorem Near.full_budget (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    let k := D-1
    let s := (A ∪ negs B).card
    h-s+D*unmatched P Q+(D*n-(crossCodes P Q).card) ≤ 7*k^2+2*k+1 ∧
    n+5 ≤ (P ∩ negs Q).card + 7*k + 6/D := by
  have ht := (a.charged l hh).2.2.2
  have hd := a.two
  have hx : D-1+1 = D := by omega
  rw [a.full_pairs l hh he,hx] at ht
  have h₁ : D*(unmatched P Q+5) ≤ D*(7*(D-1))+6 := by
    linarith only [ht,hx,congrArg (· * (D-1)) hx,Nat.zero_le (h-(A ∪ negs B).card),
      Nat.zero_le (D*n-(crossCodes P Q).card)]
  have h₂ := Nat.div_le_div_right (c := D) h₁
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < D),Nat.mul_add_div (by omega : 0 < D)] at h₂
  have := unmatched_eq P Q
  have := a.size'
  exact ⟨by omega,by omega⟩

theorem Near.sandwich (a : Near P Q A B n D C₀) (l : Layers A B h 1 (-1)) (hh : Odd h)
    (he : (A ∪ B).card+(2*D-1) ≤ (P ∪ Q).card) :
    let k := D-1
    let s := (A ∪ negs B).card
    s+D = n+unmatched P Q ∧ h+s*k ≤ (crossCodes P Q).card+6*k^2 ∧
      (crossCodes P Q).card ≤ h+s*k+k*D/2 := by
  obtain ⟨hz,_,_⟩ := a.full l he
  have hs := a.odd_total l hh hz
  have hm := a.refined_budget l hh
  rw [a.full_pairs l hh he] at hm
  refine ⟨hs.symm,?_,a.odd_upper l hh⟩
  have hf := Nat.sub_add_cancel a.limit
  have hd : D-1+1 = D := by have := a.two;omega
  linarith only [hm,hf,congrArg (· * (D-1)) hs,congrArg (· * n) hd,congrArg ((D-1) * ·) hd]

end Duo

end Directions
