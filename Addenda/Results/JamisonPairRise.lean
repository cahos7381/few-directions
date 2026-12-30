module

public import Addenda.Configurations.PairRiseExtra

/-!
# Admissible orders with one extra vacancy, and two unbounded families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Rise

theorem jamison_all_arc_orders (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=2*n-3 ∧ i+1<2*n-3 ∧ vacancies P i=j ∧ ExactOrder P N) ↔
    2*n-3≤N ∧ Even j ∧ 2≤j ∧ j+4≤2*n := by
  constructor
  · rintro ⟨P,i,rfl,hx,hm,hi,rfl,ho⟩
    have he := ho.fits.ellipse ho.1
    exact ⟨hm.ge.trans (ho.fits.count ho.1),valid hn ⟨he.general,hx⟩ (by omega)⟩
  rintro ⟨hN,he,hj,hl⟩
  obtain ⟨P,hp,-,hx,hm,hv,ho⟩ := single_all hn hN he hj hl
  exact ⟨P,0,hp,hx,hm,by omega,hv,ho⟩

theorem jamison_two_holes_upper (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hv : vacancies P i=2) :
    (lines P).card+7≤3*P.card :=
  rail_limit ⟨he.general,hx⟩ he hn hv

theorem jamison_two_holes_odd (hn : 5≤n) (hm : 2*n≤m+3) (he : Odd m) :
    Realized n m 2 N ↔ m≤N ∧ m+7≤3*n := by
  constructor
  · rintro ⟨P,rfl,ht,hx,rfl,hv,ho⟩
    exact ⟨ho.fits.count ho.1,jamison_two_holes_upper hn ht hx hv⟩
  rintro ⟨hN,hl⟩
  exact odd_build hn hm (by obtain ⟨a,ha⟩ := he;omega) he hN

theorem jamison_extra_spectrum (hn : 5≤n) (hu : m+j=2*n+1) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ExactOrder P N) ↔
    (j=2 ∧ 6≤n ∧ m≤N) ∨ (j=4 ∧ m≤N) ∨
    (6≤j ∧ n≤m ∧ Even j ∧ 2≤j ∧
      ((N=m ∧ j+2*n≤2*m+2) ∨
       (m<N ∧ j=(j-1)+(j-1)%2 ∧ 2*(j-1)≤n ∧ j-1∣n ∧ j-1∣N))) := by
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,hi,rfl,ho⟩
    exact extra_needed hn hx hi hu ho
  intro h
  have hw := extra_build hn hu (N:=N) h
  have := Threshold.first_regular hn hw
  obtain ⟨P,hp,-,hx,hm,hv,ho⟩ := hw
  exact ⟨P,0,hp,hx,hm,by omega,hv,ho⟩

theorem jamison_extra_first (hn : 5≤n) (hu : m+j=2*n+1) :
    Realized n m j N ↔ extra n m j N := by
  refine ⟨fun h => ?_,extra_build hn hu⟩
  have := Threshold.first_regular hn h
  obtain ⟨P,rfl,-,hx,rfl,rfl,ho⟩ := h
  exact extra_needed hn hx (by omega) hu ho

theorem jamison_extra_obstructions (hn : 5≤n) (hu : m+j=2*n+1) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ¬FitsOrder P m) ↔
    (j=2 ∧ 6≤n) ∨ j=4 ∨ (6≤j ∧ Even j ∧ 2*(j-1)≤n ∧ j-1∣n) := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,-,rfl,hf⟩
    exact missed_needed hn he hx hu hf
  intro h
  obtain ⟨ha,hw⟩ := missed_build hn hu h
  have := Threshold.first_regular hn hw
  obtain ⟨P,hp,he,hx,hm,hv,ho⟩ := hw
  exact ⟨P,0,hp,he,hx,hm,by omega,hv,fun hf => ha.not_ge (ho.min (by omega) hf)⟩

theorem jamison_extra_small_model (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hi : i+1<(lines P).card)
    (hu : (lines P).card+vacancies P i≤2*P.card+1) (hf : ¬FitsOrder P (lines P).card) :
    ∃ N, (lines P).card<N ∧ N≤2*P.card ∧
      Realized P.card (lines P).card (vacancies P i) N := by
  rcases hu.eq_or_lt with h|h
  · have hw := missed_build hn h (missed_needed hn he hx h hf)
    exact ⟨_,hw.1,le_rfl,hw.2⟩
  exact jamison_threshold_small_model hn he hx hi (by omega) hf

end Directions
