/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowBuckets
public import Lift30.Thresholds.WindowBad

/-!
# Counting the remaining exchanges in a wide angular sector
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.SpanCount

open Wiring Wiring.Sectors Observers Rank.Projection
variable {P X A Y U V W : Finset ℂ} {x y z p q : ℂ}
  {B D i j t r s K H L M k u : ℕ} {e f : ℂ × ℂ} {G : Finset (ℂ × ℂ)}

def positive (P : Finset ℂ) :=
  (Rank.Projection.pairs P).filter fun e => e.1.re < e.2.re

theorem oriented (hp : Clean P) (hw : Wide P) (hn : 2 ≤ P.card) :
    P.card^2 ≤ 8*(positive P).card := by
  have hs : Rank.Projection.pairs P ⊆ positive P ∪ (positive P).image Prod.swap := by
    rintro ⟨x,y⟩ he
    obtain ⟨hx,hy,hxy,hl⟩ := (pair_iff hp).mp he
    rcases lt_or_gt_of_ne (hp.re_ne hx hy hxy) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
    have h' := (pair_iff hp (x:=y) (y:=x)).mpr ⟨hy,hx,hxy.symm,by rwa [slope_symm]⟩
    exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨h',h⟩,rfl⟩)
  have he := ((card_le_card hs).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_image_le _)
  have hh := Nat.mul_le_mul_left P.card (show P.card ≤ 2*(P.card-1) by omega)
  unfold Wide at hw
  linarith only [hw,he,hh]

def remaining (P : Finset ℂ) (L H k u : ℕ) :=
  (positive P).filter (Eligible P L H k u)

theorem split_count (P : Finset ℂ) (L H k u : ℕ) :
    (positive P).card ≤ (bad P L).card + (near P L H).card + (tagged P k u).card +
      (remaining P L H k u).card := by
  have hs : positive P ⊆ bad P L ∪ near P L H ∪ tagged P k u ∪ remaining P L H k u := by
    intro e he
    obtain ⟨he',hl⟩ := mem_filter.mp he
    by_cases h : Pair P (start P L e) (start P L e+L) e
    · by_cases ha : Far P L H e
      · by_cases ht : e ∈ tagged P k u
        · exact mem_union_left _ (mem_union_right _ ht)
        exact mem_union_right _ (mem_filter.mpr ⟨he,h,ha,ht⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨he',hl,ha⟩)))
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨he',hl,h⟩)))
  apply (card_le_card hs).trans
  exact (card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)

theorem remaining_bound (hp : Clean P) (hb : LineBound P B)
    (hc : Scale B D u r s) (hh : 0 < H) :
    (remaining P (D*r) H (markWidth D) u).card ≤ (lines P).card * (2*P.card/H+1) * (3*r) := by
  let S := remaining P (D*r) H (markWidth D) u
  let E := range (lines P).card ×ˢ range (2*P.card/H+1)
  let f := key P (D*r) H
  have hs (e) (he : e ∈ S) : Eligible P (D*r) H (markWidth D) u e := (mem_filter.mp he).2
  have ht (a) (_ : a ∈ E) : (S.filter fun e => f e = a).card ≤ 3*r :=
    (sparse_fiber hp hb hc hh (fun e he => hs _ (mem_filter.mp he).1)
      (a:=a) (fun _ he => (mem_filter.mp he).2)).le
  have hl := sum_le_sum ht
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
    (fun e he => (hs e he).mem hp),sum_const,smul_eq_mul] at hl
  simpa only [E,card_product,card_range] using hl

theorem small_remaining (hp : Clean P) (hb : LineBound P B)
    (hc : Scale B K u r s) (hh : 0 < H) (hn : H ≤ P.card)
    (hm : (lines P).card ≤ D*P.card) (he : 576*D*r ≤ H) :
    64*(remaining P (K*r) H (markWidth K) u).card ≤ P.card^2 := by
  have h₁ : H*(2*P.card/H+1) ≤ 3*P.card := by
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (2*P.card) H
    omega
  apply Nat.le_of_mul_le_mul_left _ hh
  refine (Nat.mul_le_mul_left H (Nat.mul_le_mul_left 64
    ((remaining_bound hp hb hc hh).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))))).trans ?_
  linarith only [Nat.mul_le_mul_left (D*P.card*r) h₁,Nat.mul_le_mul_right (P.card^2) he]

end Directions.BandGap.Lift.SpanCount
