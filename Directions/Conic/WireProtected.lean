module

public import Directions.Conic.WireLighted

/-!
# Counting entire runs with one common final projection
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


def lost (P : Finset ℂ) (n s : ℕ) := P.filter fun p => ¬Secure P s n p

theorem lost_le (hP : Regular P) (n s : ℕ) :
    (lost P n s).card ≤ (damaged P (n+18) s).card+
      ∑ i∈range (n+1),(damaged P (n+18) (s+i)).card := by
  let D (i : ℕ) := P.filter fun p => ¬whole P (s+i) (n+18) (route P s p i)
  have hd (i) (_ : i∈range (n+1)) : (D i).card≤(damaged P (n+18) (s+i)).card := by
    apply card_le_card_of_injOn (next P (s+i+1))
    · exact fun _ h => mem_filter.mpr ⟨next_mem (mem_filter.mp h).1 _,(mem_filter.mp h).2⟩
    exact (hP.next_inj _).injOn
  have hs : lost P n s ⊆ damaged P (n+18) s ∪ (range (n+1)).biUnion D := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    by_contra he
    simp only [mem_union,damaged,D,mem_filter,mem_biUnion,mem_range,hp,true_and,not_or,
      not_not,not_exists,not_and] at he
    exact hn ⟨fun j hj => he.1 _ (by omega : j<n+18),fun i hi => he.2 i (by omega)⟩
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add le_rfl (card_biUnion_le.trans (sum_le_sum hd))))

def intactAll (P : Finset ℂ) (n : ℕ) :=
  (range (P.card-(2*n+20)) ×ˢ P).filter fun v => Secure P v.1 n v.2

theorem intact_all_card (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hn : 2*n+20≤P.card) :
    P.card^2≤(intactAll P n).card+100*(n+20)^2*(P.card*(k+10)) := by
  let M := P.card-(2*n+20)
  let B := 99*(n+18)*(P.card*(k+10))
  have hb := loss hP hm (by omega : n+18≤P.card)
  have hs : (∑ s∈range M,(lost P n s).card)≤B+(n+1)*B := by
    apply (sum_le_sum fun s _ => lost_le hP n s).trans
    rw [sum_add_distrib]
    refine Nat.add_le_add ((sum_le_sum_of_subset (range_mono (by unfold M;omega))).trans hb) ?_
    apply le_trans _ (Nat.mul_le_mul_left _ hb)
    exact spread_sum (fun s => (damaged P (n+18) s).card) (by unfold M;omega)
  have he : (intactAll P n).card + (∑ s∈range M,(lost P n s).card) = M*P.card := by
    rw [intactAll,card_filter,sum_product,←sum_add_distrib]
    have h (i) (_ : i∈range M) :
        (∑ p∈P, if Secure P i n p then 1 else 0)+(lost P n i).card=P.card := by
      rw [←card_filter]
      exact card_filter_add_card_filter_not (fun p => Secure P i n p)
    rw [sum_congr rfl h,sum_const,smul_eq_mul,card_range]
  have hl : P.card^2≤(intactAll P n).card+(B+(n+1)*B)+(2*n+20)*P.card := by
    have hh := Nat.add_le_add_left hs (intactAll P n).card
    rw [he] at hh
    unfold M at hh
    rw [Nat.sub_mul,←sq,Nat.sub_le_iff_le_add] at hh
    exact hh
  apply hl.trans
  unfold B
  simp only [add_assoc]
  apply Nat.add_le_add_left
  ring_nf
  omega

end Wiring

end Directions
