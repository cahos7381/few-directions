module

public import Lift30.Background.Rigidity.CloseSharpSpectrum

/-!
# Sharp depth bound and the complete finite-order four-vacancy spectrum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Rim

/-- Every prescribed ratio of odd order has a normalized representative
whose minimum vacancy count over all affine frames is one more than that order. -/
theorem jamison_depth_minimum {d : ℕ} {δ : ℂ} (hr : 1<r) (hd : 1<d) (ho : Odd d)
    (hz : IsPrimitiveRoot δ d) :
    ∃ S, Pair S r d δ ∧ ExactOrder S (2*r*d) ∧
      IsLeast {j | Attained S j} (d+1) := by
  obtain ⟨f,hc⟩ := front_make hr hd ho hz
  exact ⟨_,f,f.border.exact_order (by have := f.slack hr;omega),f.attains hr hc,
    fun _ h => f.vacancy_bound hr h⟩

theorem jamison_depth_witness {d : ℕ} (hr : 1<r) (hd : 1<d) (ho : Odd d) :
    Realized (r*d+1) (2*r*d-2) (d+1) (2*r*d) :=
  min_exists hr hd ho

theorem jamison_four_vacancy_spectrum (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=2*n-4 ∧ vacancies P i=4 ∧ ExactOrder P N) ↔
    (Even n ∧ 2*n-4≤N ∧ Even N) ∨ (Odd n ∧ (N=2*n-4 ∨ (n%6=1 ∧ N=2*n-2))) := by
  constructor
  · rintro ⟨P,i,rfl,hx,hm,hv,he⟩
    exact four_required hn hx hm hv he
  intro h
  obtain ⟨P,hp,-,hx,hm,hv,he⟩ := four_witness hn h
  exact ⟨P,0,hp,hx,hm,hv,he⟩

theorem jamison_four_vacancy_witness (hn : 5≤n) :
    Realized n (2*n-4) 4 N ↔ fourOrders n N := by
  refine ⟨?_,four_witness hn⟩
  rintro ⟨P,rfl,-,hx,hm,hv,he⟩
  exact four_required hn hx hm hv he

end Directions
