module

public import Lift30.Background.Structure.BorderOrderReturn

/-!
# All finite least orders and affine class counts at the two-vacancy threshold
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

/-- For n=2q the keys are the integers 0< i<N/n coprime to N/2, for even N. -/
theorem jamison_shift_keys (hq : 3≤k) (hN : 4*k-2<N) :
    Set.BijOn (shiftClass k N) ↑(shiftKeys k N) (Turn.Margin.classes (2*k) N) ∧
    (Turn.Margin.classes (2*k) N).ncard=(shiftKeys k N).card := by
  have h := shift_bij hq hN
  exact ⟨h,by rw [←h.ncard_eq,Set.ncard_coe_finset]⟩

/-- For n=2q+1 take 0<2i<N with gcd(i,N)=1 and n(N-2i)<N. -/
theorem jamison_missing_keys (hq : 3≤k) (hN : 4*k<N) :
    Set.BijOn (holeClass k N) ↑(holeKeys k N) (Turn.Margin.classes (2*k+1) N) ∧
    (Turn.Margin.classes (2*k+1) N).ncard=(holeKeys k N).card := by
  have h := hole_bij hq hN
  exact ⟨h,by rw [←h.ncard_eq,Set.ncard_coe_finset]⟩

/-- Exactly which prescribed least polygon orders allow a pair with two vacancies
at the equality threshold, outside the polygon of order equal to the direction count. -/
theorem jamison_path_spectrum (hn : 6≤n) (hN : 2*n-2<N) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=2*n-2 ∧ vacancies P i=2 ∧ ExactOrder P N) ↔
    (Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N)) := by
  rw [←class_exists hn hN]
  constructor
  · rintro ⟨P,i,hp,hx,hm,hv,he⟩
    exact ⟨_,to_class hn hN hp hx hm hv he⟩
  intro h
  obtain ⟨P,hp,-,hx,hm,hv,he⟩ := class_realized hn h
  exact ⟨P,0,hp,hx,hm,hv,he⟩

theorem jamison_path_realization (hn : 6≤n) (hN : 2*n-2<N) :
    Realized n (2*n-2) 2 N ↔ (Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N)) := by
  rw [←class_exists hn hN]
  refine ⟨?_,class_realized hn⟩
  rintro ⟨P,hp,-,hx,hm,hv,he⟩
  exact ⟨_,to_class hn hN hp hx hm hv he⟩

end Directions
