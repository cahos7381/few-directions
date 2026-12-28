module

public import Directions.Conic.WirePaths
public import Directions.NearMinimum.WireHeavy

/-!
# A linear loss bound for the strengthened local tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}

def spoiled (P : Finset ℂ) (s : ℕ) := P.filter fun p => ¬Safe P s p
def broken (P : Finset ℂ) (n s : ℕ) := P.filter fun p => ¬Intact P s n p

theorem spoiled_le (hP : Regular P) (s : ℕ) :
    (spoiled P s).card ≤ (fail P s).card + (damaged P 18 s).card := by
  let B := P.filter fun p => ¬whole P s 18 (next P (s+1) p)
  have hb : B.card ≤ (damaged P 18 s).card :=
    card_le_card_of_injOn (next P (s+1))
      (fun p hp => mem_filter.mpr ⟨next_mem (mem_filter.mp hp).1 _,(mem_filter.mp hp).2⟩)
      (hP.next_inj _).injOn
  have hs : spoiled P s ⊆ fail P s∪B := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    simp only [mem_union,fail,mem_filter,B,hp,true_and]
    exact not_and_or.mp h
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left hb _))

theorem broken_le (P : Finset ℂ) (n s : ℕ) :
    (broken P n s).card ≤ ∑ i∈range n,(spoiled P (s+i)).card := by
  apply le_trans _ (card_biUnion_le (t:=fun i => spoiled P (s+i)))
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  unfold Intact at he
  push Not at he
  obtain ⟨i,hi,he⟩ := he
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,he⟩⟩

theorem strengthen_loss (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hn : 18≤P.card) (hr : r≤P.card-18) :
    (∑ s∈range (P.card-18-r), (broken P r s).card) ≤ 1881*r*(P.card*(k+10)) := by
  have h₁ := loss hP hm hn
  have h₂ := loss hP hm (show 1≤P.card by omega)
  have hf : (∑ s∈range (P.card-18), (fail P s).card)≤99*1*(P.card*(k+10)) := by
    apply le_trans _ h₂
    have h : fail P=damaged P 1 := by ext s p;simp [fail,damaged,whole]
    rw [h]
    exact sum_le_sum_of_subset (range_mono (by omega))
  have hu : (∑ s∈range (P.card-18), (spoiled P s).card)≤1881*(P.card*(k+10)) := by
    apply (sum_le_sum fun s _ => spoiled_le hP s).trans
    rw [sum_add_distrib]
    omega
  apply (sum_le_sum fun i _ => broken_le P r i).trans
  apply (spread_sum (fun i => (spoiled P i).card) (by omega : P.card-18-r+r≤P.card-18)).trans
  exact (Nat.mul_le_mul_left _ hu).trans_eq (by ring)

def intactPairs (P : Finset ℂ) (n : ℕ) :=
  (range (P.card-18-n) ×ˢ P).filter fun y => Intact P y.1 n y.2

theorem intact_card (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hr : 1≤r) (hn : 18+r≤P.card) :
    P.card^2 ≤ (intactPairs P r).card+1900*r*(P.card*(k+10)) := by
  have he : (intactPairs P r).card+(∑ s∈range (P.card-18-r), (broken P r s).card) =
      (P.card-18-r)*P.card := by
    rw [intactPairs,card_filter,sum_product,←sum_add_distrib]
    have h (i) (_ : i∈range (P.card-18-r)) :
        (∑ p∈P, if Intact P i r p then 1 else 0)+(broken P r i).card=P.card := by
      rw [←card_filter]
      exact card_filter_add_card_filter_not (fun p => Intact P i r p)
    rw [sum_congr rfl h,sum_const,smul_eq_mul,card_range]
  have hh := strengthen_loss hP hm (by omega) (by omega : r≤P.card-18)
  have hb : (18+r)*P.card ≤ 19*r*(P.card*(k+10)) :=
    Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.sub_sub,Nat.sub_mul,←sq] at he
  rw [Nat.sub_sub] at hh
  have hl := Nat.sub_le_iff_le_add.mp he.ge
  linarith only [hl,hb,hh]

end Wiring

end Directions
