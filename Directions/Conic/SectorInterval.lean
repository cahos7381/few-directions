module

public import Directions.NearMinimum.WireSwap

/-!
An interval-neighborhood criterion for complete crossing rectangles.
All ranks are those of the actual projection sweep.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

variable {α β : Type*} {A : Finset α} {B : Finset β} {r : ℕ}

theorem row_rectangle (R : α → β → Prop) (k : β → ℤ)
    (hi : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      k b ≤ k c → k c ≤ k d → R a b → R a d → R a c)
    (hr : 0 < r)
    (hd : (A.card+B.card)*(r-1) < ∑ a ∈ A, (B.filter (R a)).card) :
    ∃ X ⊆ A, ∃ Y ⊆ B, r ≤ X.card ∧ r ≤ Y.card ∧
      (∀ x ∈ X, ∀ y ∈ Y, R x y) ∧
      (∀ b ∈ Y, ∀ c ∈ B, ∀ d ∈ Y, k b ≤ k c → k c ≤ k d → c ∈ Y) := by
  let S (a : α) := B.filter (R a)
  let T (a : α) (b : β) := (S a).filter fun z => k b ≤ k z
  let good (a : α) (b : β) := b ∈ S a ∧ r ≤ (T a b).card
  have hrow (a : α) : (S a).card ≤ (B.filter (good a)).card + (r-1) := by
    let E := (S a).filter fun z => ¬good a z
    have he : E.card < r := by
      rcases E.eq_empty_or_nonempty with h|h
      · rw [h,card_empty]
        exact hr
      obtain ⟨b,hb,hmin⟩ := E.exists_min_image k h
      have hbs := (mem_filter.mp hb).1
      have hsub : E ⊆ T a b := by
        intro c hc
        exact mem_filter.mpr ⟨(mem_filter.mp hc).1, hmin c hc⟩
      have hlt : (T a b).card < r := Nat.lt_of_not_ge fun hge =>
        (mem_filter.mp hb).2 ⟨hbs,hge⟩
      exact lt_of_le_of_lt (card_le_card hsub) hlt
    have htot := card_filter_add_card_filter_not (s := S a) (good a)
    have hsmall := card_le_card (filter_subset_filter (good a) (filter_subset (R a) B))
    change ((S a).filter (good a)).card ≤ (B.filter (good a)).card at hsmall
    change _ + E.card = (S a).card at htot
    omega
  have hsum : (∑ a ∈ A, (B.filter (good a)).card) =
      ∑ b ∈ B, (A.filter (fun a => good a b)).card := by
    calc
      _ = ∑ a ∈ A, ∑ b ∈ B, if good a b then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro a _
        simp
      _ = ∑ b ∈ B, ∑ a ∈ A, if good a b then 1 else (0 : ℕ) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro b _
        simp
  have hlarge : (∑ _ ∈ B, (r-1)) < ∑ b ∈ B, (A.filter (fun a => good a b)).card := by
    have hs := sum_le_sum (s := A) (fun a _ => hrow a)
    rw [sum_add_distrib, hsum, sum_const_nat (m := r-1) (fun _ _ => rfl)] at hs
    rw [sum_const_nat (m := r-1) (fun _ _ => rfl)]
    rw [Nat.add_mul] at hd
    change _ < ∑ a ∈ A, (S a).card at hd
    omega
  obtain ⟨b,hb,hbig⟩ := exists_lt_of_sum_lt hlarge
  let X := A.filter fun a => good a b
  have hx : r ≤ X.card := by
    change r-1 < X.card at hbig
    omega
  obtain ⟨a,ha,hmin⟩ := X.exists_min_image (fun z => (T z b).card)
    (card_pos.mp (hr.trans_le hx))
  have hag : good a b := (mem_filter.mp ha).2
  have hs (x : α) (z : β) (hz : z ∈ T x b) :
      z ∈ B ∧ k b ≤ k z ∧ R x z := by
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact ⟨(mem_filter.mp h).1,h',(mem_filter.mp h).2⟩
  refine ⟨X,filter_subset _ _, T a b, (fun z hz => (hs a z hz).1), hx, hag.2, ?_, ?_⟩
  · intro x hxx y hy
    obtain ⟨hxa,hxg⟩ := mem_filter.mp hxx
    obtain ⟨hyB,hby,hay⟩ := hs a y hy
    have hxb := (mem_filter.mp hxg.1).2
    by_contra hxy
    have hsub : T x b ⊆ T a b := by
      intro z hz
      obtain ⟨hzB,hbz,hxz⟩ := hs x z hz
      have hzy : k z ≤ k y := le_of_not_gt fun he =>
        hxy (hi x hxa b hb y hyB z hzB hby he.le hxb hxz)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hzB,hi a (mem_filter.mp ha).1 b hb z hzB
        y hyB hbz hzy (mem_filter.mp hag.1).2 hay⟩,hbz⟩
    have hss : T x b ⊂ T a b := (ssubset_iff_of_subset hsub).mpr
      ⟨y, hy, fun hy' => hxy (hs x y hy').2.2⟩
    exact (card_lt_card hss).not_ge (hmin x hxx)
  intro u hu v hv w hw huv hvw
  obtain ⟨huB,hbu,hau⟩ := hs a u hu
  obtain ⟨hwB,_,haw⟩ := hs a w hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hi a (mem_filter.mp ha).1 u huB v hv w hwB
    huv hvw hau haw⟩,hbu.trans huv⟩

end Directions.Wiring.Sectors
