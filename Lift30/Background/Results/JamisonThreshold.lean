module

public import Lift30.Background.Structure.EdgeSpectrumReplace

/-!
# The full parameter spectrum for two adjacent directions up to and including equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Threshold

/-- The equality case, stated in arithmetic terms. The index condition
requires two actual slopes, including when m=n. -/
theorem jamison_equality_spectrum (hn : 5≤n) (hu : m+j=2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ExactOrder P N) ↔
    (j=2 ∧ ((n=5 ∧ 9≤N) ∨ (6≤n ∧ (N=m ∨ (m<N ∧
      ((Even n ∧ Even N) ∨ (Odd n ∧ (N%4≠2 ∨ 4*n<N)))))))) ∨
    (j=4 ∧ ((Even n ∧ m≤N ∧ Even N) ∨ (Odd n ∧ (N=m ∨ (n%6=1 ∧ N=m+2))))) ∨
    (6≤j ∧ Even j ∧ ((N=m ∧ 2*j≤m+2) ∨ (m<N ∧ 2*j≤n ∧ j∣n ∧ j∣N))) := by
  have ht : (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ExactOrder P N) ↔ edge n m j N := by
    constructor
    · rintro ⟨P,i,rfl,hx,rfl,hi,rfl,ho⟩
      exact edge_needed hn hx hi hu ho
    intro h
    have hw := edge_build hn hu h
    have := first_regular hn hw
    obtain ⟨P,hp,-,hx,hm,hv,he⟩ := hw
    exact ⟨P,0,hp,hx,hm,by omega,hv,he⟩
  rw [ht]
  unfold edge Margin.allowedOrder Rim.fourOrders high
  refine or_congr (and_congr_right fun hj => ?_) (or_congr (and_congr_right fun hj => ?_) Iff.rfl)
  · rw [show 2*n-2=m by omega]
  rw [show 2*n-4=m by omega,show 2*n-2=m+2 by omega]

theorem jamison_threshold_spectrum (hn : 5≤n) (hu : m+j≤2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ExactOrder P N) ↔ numerical n m j N := by
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,hi,rfl,ho⟩
    exact Threshold.needed hn hx hi hu ho
  intro h
  have hw := Threshold.build hn h
  have := first_regular hn hw
  obtain ⟨P,hp,-,hx,hm,hv,he⟩ := hw
  exact ⟨P,0,hp,hx,hm,by omega,hv,he⟩

theorem jamison_threshold_first (hn : 5≤n) (hu : m+j≤2*n) :
    Realized n m j N ↔ numerical n m j N := by
  refine ⟨fun h => ?_,Threshold.build hn⟩
  have := first_regular hn h
  obtain ⟨P,rfl,-,hx,rfl,rfl,ho⟩ := h
  exact Threshold.needed hn hx (by omega) hu ho

theorem jamison_threshold_obstructions (hn : 5≤n) (hu : m+j≤2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ¬FitsOrder P m) ↔
    (m+j<2*n ∧ j=2 ∧ (m+3=2*n ∨ m+4=2*n ∧ Even n)) ∨
    (m+j=2*n ∧ (j=2 ∨ (j=4 ∧ (Even n ∨ n%6=1)) ∨
      (6≤j ∧ Even j ∧ 2*j≤n ∧ j∣n))) := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,hi,rfl,hf⟩
    exact obstruction_needed hn he hx hi hu hf
  intro h
  obtain ⟨N,ha,-,hw⟩ := obstruction_witness hn h
  have := first_regular hn hw
  obtain ⟨P,hp,he,hx,hm,hv,ho⟩ := hw
  exact ⟨P,0,hp,he,hx,hm,by omega,hv,fun hf => ha.not_ge (ho.min (by omega) hf)⟩

/-- Every exceptional tuple, including one first observed at an irrational
angle, has a model with exactly the same n,m,j in a polygon of order at most 2n. -/
theorem jamison_threshold_small_model (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hi : i+1<(lines P).card)
    (hu : (lines P).card+vacancies P i≤2*P.card) (hf : ¬FitsOrder P (lines P).card) :
    ∃ N, (lines P).card<N ∧ N≤2*P.card ∧
      Realized P.card (lines P).card (vacancies P i) N :=
  obstruction_witness hn (obstruction_needed hn he hx hi hu hf)

theorem jamison_threshold_optimal (hn : 5≤n) (hu : m+j=2*n) (hj : 6≤j)
    (he : Even j) (ht : 2*j≤n) (hd : j∣n) :
    IsLeast {N | m<N ∧ Realized n m j N} (2*n) := by
  refine ⟨⟨by omega,high_build hn hu hj
    ⟨he,.inr ⟨by omega,ht,hd,dvd_mul_of_dvd_right hd _⟩⟩⟩,?_⟩
  rintro N ⟨ha,hw⟩
  have := first_regular hn hw
  obtain ⟨P,rfl,-,hx,rfl,rfl,ho⟩ := hw
  exact high_least hn hx (by omega) hu hj ho ha

end Directions
