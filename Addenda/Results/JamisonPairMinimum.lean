module

public import Addenda.Configurations.PairMinimumOutside

/-!
# Complete direction range and the minimum exceptional order without a finiteness hypothesis
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Rise Turn.Minimum

theorem jamison_pair_range (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=2) ↔ n≤m ∧ m+7≤3*n := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,hv⟩
    have hP : Regular P := ⟨he.general,hx⟩
    exact ⟨n_lower hP (by omega),rail_limit hP he hn hv⟩
  rintro ⟨hm,hl⟩
  obtain ⟨N,hw⟩ : ∃ N,Realized n m 2 N := by
    rcases Minimum.every hn hm hl with h|⟨-,-,h⟩ <;> exact ⟨_,h⟩
  obtain ⟨P,hp,he,hx,hc,hv,-⟩ := hw
  exact ⟨P,0,hp,he,hx,hc,hv⟩

theorem jamison_pair_minimum (hn : 5≤n) (hm : n≤m) (hl : m+7≤3*n) :
    IsLeast {N | Realized n m 2 N} (if Odd n ∧ m+7=3*n then m+1 else m) :=
  Minimum.least hn hm hl

theorem jamison_pair_exceptional (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=2 ∧ ¬FitsOrder P m) ↔
    n≤m ∧ m+7≤3*n ∧ (2*n≤m+3 ∨ 2*n=m+4 ∧ Even n) := by
  constructor
  · rintro ⟨P,i,rfl,he,hx,rfl,hv,hf⟩
    exact obstruction hn he hx hv hf
  intro h
  have hh : n≤m := h.1
  obtain ⟨P,hp,he,hx,hc,hv,ho⟩ := next_build hn h
  exact ⟨P,0,hp,he,hx,hc,hv,fun hf => (next_bounds n m).1.not_ge (ho.min (by omega) hf)⟩

theorem jamison_pair_exceptional_minimum (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hv : vacancies P i=2) (hf : ¬FitsOrder P (lines P).card) :
    IsLeast {N | (lines P).card<N ∧ Realized P.card (lines P).card 2 N}
      (if Even P.card ∧ Even (lines P).card then (lines P).card+2 else (lines P).card+1) :=
  next_min hn (obstruction hn he hx hv hf)

end Directions
