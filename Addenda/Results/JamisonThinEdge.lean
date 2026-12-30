module

public import Addenda.Configurations.ThinEdgeHost

/-!
# Beyond equality by one vacancy at all direction deficits of at least five
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Wheel

theorem jamison_one_beyond (hn : 5≤P.card) (hh : 5≤h) :
    (OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧ (lines P).card+h=2*P.card ∧
      j≤h+1 ∧ ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧
        vacancies (P.image F) i=j) ↔
    j=h+h%2 ∧ ∃ (k : ℕ) (g : ℂ), 2≤k ∧ ‖g‖=1 ∧ Distinct (g^h) (2*k) ∧
      (k:ℝ)*angle (g^h)<2*Real.pi ∧ ∃ F : PlaneMap, P.image F=layers g h k := by
  rw [←Rim.presentation,one_extra hn hh]
  constructor
  · rintro ⟨he,k,w,o,ha,hf⟩
    exact ⟨he,k,w,o.width,o.unit,o.distinct,ha,hf⟩
  rintro ⟨he,k,w,hk,hw,hd,ha,hf⟩
  exact ⟨he,k,w,⟨hw,hd,hk,by omega⟩,ha,hf⟩

theorem jamison_one_beyond_orders (hn : 5≤n) (hh : 5≤h) (hm : m+h=2*n) (hj : j≤h+1) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ i+1<m ∧ vacancies P i=j ∧ ExactOrder P N) ↔
    n≤m ∧ Even j ∧ 2≤j ∧
      ((N=m ∧ j+2*n≤2*m+2) ∨
       (m<N ∧ j=h+h%2 ∧ 2*h≤n ∧ h∣n ∧ h∣N)) := by
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,hi,rfl,ho⟩
    exact plus_needed hn hx hi hh hm hj ho
  intro h'
  obtain ⟨P,hp,-,hx,hm',hv,ho⟩ := plus_build hn hh hm h'
  exact ⟨P,0,hp,hx,hm',by have := h'.1;omega,hv,ho⟩

theorem jamison_one_beyond_first (hn : 5≤n) (hh : 5≤h) (hm : m+h=2*n) (hj : j≤h+1) :
    Realized n m j N ↔ plusOrders n m h j N := by
  refine ⟨fun h' => ?_,plus_build hn hh hm⟩
  have := Threshold.first_regular hn h'
  obtain ⟨P,rfl,-,hx,rfl,rfl,ho⟩ := h'
  exact plus_needed hn hx (by omega) hh hm hj ho

theorem jamison_one_beyond_classes (hh : 5≤h) (hk : 2≤k) (hr : 2*k≤r) :
    Set.BijOn (fun i => affineClass (polygonStack h k r i))
      ↑(indices k r) (outsideClasses h k r) ∧
      (outsideClasses h k r).ncard=(indices k r).card := by
  rw [outside_eq hh hk]
  exact ⟨class_bij (by omega) hk hr,class_count (by omega) hk hr⟩

theorem jamison_one_beyond_symmetries (hn : 5≤P.card) (he : OnEllipse P)
    (hf : ¬FitsOrder P (lines P).card) (hh : 5≤h)
    (hm : (lines P).card+h=2*P.card) (hj : j≤h+1) (ha : Attained P j) :
    (automorphisms P).ncard=2*h :=
  plus_symmetry hn he hf hh hm hj ha

end Directions
