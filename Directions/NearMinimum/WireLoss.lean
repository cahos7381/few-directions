module

public import Directions.NearMinimum.WireHoles

/-!
# Charging failed local tests to missing incidences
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

def fail (P : Finset ℂ) (s : ℕ) := P.filter fun p => ¬Good P s p
def damaged (P : Finset ℂ) (r s : ℕ) := P.filter fun p => ¬whole P s r p

theorem cold_preimage {f : ℂ → ℂ} (ha : Set.MapsTo f ↑P ↑P) (hi : Function.Injective f) :
    (P.filter fun p => ¬busy P s (f p)).card≤(cold P s).card :=
  card_le_card_of_injOn f (fun _ h => mem_filter.mpr ⟨ha (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    hi.injOn

theorem fail_le (hP : Regular P) (s : ℕ) :
    (fail P s).card ≤ 11*(cold P s).card := by
  let U (i : ℕ) := P.filter fun p => ¬busy P s (across P s p i)
  let V (i : ℕ) := P.filter fun p => ¬busy P s (along P s p i)
  have hu : ((range 6).biUnion U).card ≤ 6*(cold P s).card := by
    apply le_trans card_biUnion_le
    simpa only [sum_const,smul_eq_mul,card_range] using
      sum_le_sum (s:=range 6) (g:=fun _ => (cold P s).card) (f:=fun i => (U i).card)
        (fun i _ => cold_preimage (fun _ hp => next_mem hp (s+i)) (hP.next_inj _))
  have hv : ((range 4).biUnion V).card ≤ 4*(cold P s).card := by
    apply le_trans card_biUnion_le
    simpa only [sum_const,smul_eq_mul,card_range] using
      sum_le_sum (s:=range 4) (g:=fun _ => (cold P s).card) (f:=fun i => (V i).card)
        (fun i _ => cold_preimage (f:=fun p => along P s p i)
          (fun _ hp => next_mem (next_mem hp _) _) ((hP.next_inj _).comp (hP.next_inj _)))
  have hs : fail P s ⊆ cold P s∪(range 6).biUnion U∪(range 4).biUnion V := by
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    by_contra hn
    simp only [mem_union,not_or,mem_biUnion,mem_range,U,V,cold,mem_filter,hp,true_and,
      not_not,not_exists,not_and] at hn
    exact hf ⟨hn.1.1,hn.1.2,hn.2⟩
  have he := (card_le_card hs).trans (card_union_le ..)
  have := card_union_le (cold P s) ((range 6).biUnion U)
  omega

theorem damage_le (P : Finset ℂ) (r s : ℕ) :
    (damaged P r s).card≤∑ i∈range r, (fail P (s+i)).card := by
  apply le_trans _ (card_biUnion_le (t:=fun i => fail P (s+i)))
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  unfold whole at he
  push Not at he
  obtain ⟨i,hi,he⟩ := he
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,he⟩⟩

theorem spread_sum (f : ℕ → ℕ) (ha : n+r≤m) :
    (∑ s∈range n, ∑ i∈range r, f (s+i)) ≤ r*∑ s∈range m, f s := by
  rw [sum_comm]
  have hh (i) (hi : i∈range r) := slide f (n:=n) (i:=i)
    (show n+i≤m by have := mem_range.mp hi;omega)
  simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum hh

theorem loss (hP : Regular P) (hm : (slopeSet P).card≤P.card+k) (hr : r≤P.card) :
    (∑ s∈range (P.card-r), (damaged P r s).card) ≤ 99*r*(P.card*(k+10)) := by
  have hh : (∑ s∈range P.card,(cold P s).card)≤9*(P.card*(k+10)) := by
    apply (sum_le_sum fun i _ => cold_le P i).trans
    have he := holes_count (k:=k+9) hP (by omega)
    rw [←show k+9+1=k+10 by rfl,←he]
    exact spread_sum (fun i => (holes P i).card) (by omega : P.card+9≤P.card+(k+9))
  have hf : (∑ s∈range P.card,(fail P s).card)≤99*(P.card*(k+10)) := by
    apply (sum_le_sum fun i _ => fail_le hP i).trans
    rw [←mul_sum]
    omega
  apply (sum_le_sum fun i _ => damage_le P r i).trans
  apply (spread_sum (fun i => (fail P i).card) (by omega : P.card-r+r≤P.card)).trans
  exact (Nat.mul_le_mul_left _ hf).trans_eq (by ring)

end Wiring

end Directions
