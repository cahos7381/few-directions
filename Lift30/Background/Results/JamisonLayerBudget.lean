module

public import Lift30.Background.Orders.PetalLevel

/-!
# The smallest vacancy budget, also for a prescribed least polygon order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


/-- The parameter j is an even budget for the unpaired endpoints. -/
theorem jamison_ellipse_budget (hn : 5≤n) (hm : m+5≤2*n) (hj : Even j) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ ¬FitsOrder P m ∧ i+1<m ∧ vacancies P i≤j) ↔
    ∃ h k, 2≤k ∧ m=(2*k-1)*h ∧ 2*n≤m+h ∧ n≤k*j := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,hf,hi,hu⟩
    obtain ⟨h,k,_,⟨-,hk,-,hl,hc⟩,-,ha⟩ := jamison_layer_stability hn he hx hm hf
    exact ⟨h,k,hk,hl,by omega,(ha i hi).1.trans (Nat.mul_le_mul_left _ hu)⟩
  rintro ⟨h,k,hk,hl,hb,hu⟩
  have hc := counts_of_factor hl hk hm hb
  obtain ⟨P,hp,he,hx,hs,hv,hf⟩ := hc.raise hn hm hu hj
  have := hc.n_le
  exact ⟨P,0,hp,he,hx,hs,hf,by omega,hv⟩

/-- All finite least orders, with a witness using the first two slopes. -/
theorem jamison_order_budget (hn : 5≤n) (hm : m+5≤2*n) (hj : Even j) (ha : m<N) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ ExactOrder P N ∧ i+1<m ∧ vacancies P i≤j) ↔
    ∃ h k, 2≤k ∧ m=(2*k-1)*h ∧ 2*n≤m+h ∧ h∣N ∧ n≤k*j := by
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,he,hi,hu⟩
    have ho := he.fits.ellipse he.1
    have hp := n_lower (P:=P) ⟨ho.general,hx⟩ (by omega)
    have hf : ¬FitsOrder P (lines P).card := fun h => ha.not_ge (he.min (by omega) h)
    obtain ⟨h,k,_,⟨-,hk,-,hl,hc⟩,ht,hw⟩ := jamison_layer_stability hn ho hx hm hf
    exact ⟨h,k,hk,hl,by omega,(ht N he.1 he.fits).1,(hw i hi).1.trans (Nat.mul_le_mul_left _ hu)⟩
  rintro ⟨h,k,hk,hl,hb,hd,hu⟩
  have hc := counts_of_factor hl hk hm hb
  obtain ⟨P,hp,-,hx,hs,hv,he⟩ := hc.at_most hn hm ha hd hu hj
  have := hc.n_le
  exact ⟨P,0,hp,hx,hs,he,by omega,hv⟩

theorem jamison_layer_equality (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+5≤2*P.card)
    (hf : ¬FitsOrder P (lines P).card) (hi : i+1<(lines P).card)
    (hu : (lines P).card+vacancies P i=2*P.card) :
    Even (vacancies P i) ∧ ∃ k, 2≤k ∧ P.card=k*vacancies P i ∧
      ∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct (g^(vacancies P i)) (2*k) ∧
        P.image F=layers g (vacancies P i) k :=
  Petals.equality hn he hx hm hf hi hu

theorem jamison_layer_equal_iff (hn : 5≤n) (hm : m+5≤2*n) (hu : m+j=2*n) (ha : m<N) :
    Realized n m j N ↔ Even j ∧ (∃ k, 2≤k ∧ n=k*j) ∧ j∣N := by
  refine ⟨?_,fun ⟨he,⟨k,hk,hs⟩,hd⟩ => from_equal hn hm hu he hk hs ha hd⟩
  rintro ⟨P,rfl,he,hx,rfl,rfl,ho⟩
  have hp : Regular P := ⟨he.general,hx⟩
  have hv := n_lower hp (by omega)
  have hf : ¬FitsOrder P (lines P).card := fun h => ha.not_ge (ho.min (by omega) h)
  obtain ⟨hh,k,hk,hs,F,g,hg,-,hF⟩ := Petals.equality hn he hx hm hf (by omega : 0+1<(lines P).card) hu
  exact ⟨hh,⟨k,hk,hs⟩,((layers_order hn (by omega) hk hg hF ho.1).mp ho.fits).1⟩

end Directions
