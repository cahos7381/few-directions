module

public import Lift30.Background.Structure.BorderFullCases

/-!
# The two-vacancy equality line for all n at least five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Margin

/-- Exactly two consecutive runs, classified by the shorter of the two gaps. -/
theorem jamison_full_pair (hn : 5≤P.card) :
    ((lines P).card=2*P.card-2 ∧ FitsOrder P (2*P.card-2) ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) i=2) ↔
    ∃ r, 1≤r ∧ r+2≤P.card/2 ∧ affineClass P=affineClass (twoBlocks P.card r) := by
  refine ⟨fun h => FullPair.form h hn,?_⟩
  rintro ⟨r,hr,ht,he⟩
  exact full_of_shape hn hr ht he

theorem jamison_full_pair_classes (hn : 5≤n) :
    Set.BijOn (fun r => affineClass (twoBlocks n r)) ↑(Icc 1 (n/2-2)) (fullClasses n) ∧
      (fullClasses n).ncard=n/2-2 := by
  refine ⟨full_bij hn,?_⟩
  rw [←(full_bij hn).ncard_eq,Set.ncard_coe_finset,Nat.card_Icc]
  omega

theorem jamison_full_pair_symmetries (hn : 5≤P.card) (h : FullPair P) :
    (automorphisms P).ncard=if Even P.card then 2 else 1 :=
  h.aut hn

/-- Equality with two vacancies, including the regular-polygon case and n=5.
No preliminary lower bound on the prescribed least order is necessary. -/
theorem jamison_two_vacancy_spectrum (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=2*n-2 ∧ vacancies P i=2 ∧ ExactOrder P N) ↔
    (n=5 ∧ 9≤N) ∨
      (6≤n ∧ (N=2*n-2 ∨ (2*n-2<N ∧
        ((Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N)))))) := by
  constructor
  · rintro ⟨P,i,rfl,hx,hm,hv,he⟩
    exact order_needed hn hx hm hv he
  intro h
  obtain ⟨P,hp,-,hx,hm,hv,he⟩ := order_witness h
  exact ⟨P,0,hp,hx,hm,hv,he⟩

theorem jamison_two_vacancy_witness (hn : 5≤n) :
    Realized n (2*n-2) 2 N ↔ allowedOrder n N := by
  refine ⟨?_,order_witness⟩
  rintro ⟨P,rfl,-,hx,hm,hv,he⟩
  exact order_needed hn hx hm hv he

end Directions
