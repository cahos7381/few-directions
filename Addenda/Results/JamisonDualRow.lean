module

public import Addenda.Limits.DualRowRange

/-!
# Exact spectra with two vacant incidences for even point sets or odd host orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.DoubleArc

theorem jamison_even_order_of_pair (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hv : vacancies P i=2) (hp : Even P.card)
    (hm : Even (lines P).card) (hN : 0<N) (ho : FitsOrder P N) : Even N :=
  even_order hn he hx hv hp hm hN ho

theorem jamison_parity_pair (hn : 5≤n) (hv : Even n ∨ Odd N) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=2 ∧ ExactOrder P N) ↔ basic n m N := by
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,h,ho⟩
    exact basic_needed hn hx h ho
  intro h
  obtain ⟨P,hp,-,hx,hm,h,ho⟩ := build_basic hn h hv
  exact ⟨P,0,hp,hx,hm,h,ho⟩

theorem jamison_even_pair_first (hn : 5≤n) (hp : Even n) :
    Realized n m 2 N ↔
      n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+4) ∧ (Even m → Even N) := by
  constructor
  · rintro ⟨P,rfl,-,hx,rfl,h,ho⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := basic_needed hn hx h ho
    exact ⟨h₁,h₂,h₃,by omega,h₅ hp⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  apply build_basic hn _ (.inl hp)
  exact ⟨h₁,h₂,h₃,by by_cases he : 2*n=m+4;exact .inr (.inr ⟨he,hp⟩);omega,fun _ => h₅⟩

theorem jamison_odd_host_first (hn : 5≤n) (hp : Odd n) (hN : Odd N) :
    Realized n m 2 N ↔ n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+3) := by
  have hv := Nat.not_even_iff_odd.mpr hp
  constructor
  · rintro ⟨P,rfl,-,hx,rfl,h,ho⟩
    obtain ⟨h₁,h₂,h₃,h₄,-⟩ := basic_needed hn hx h ho
    exact ⟨h₁,h₂,h₃,by tauto⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact build_basic hn ⟨h₁,h₂,h₃,by tauto,fun h => (hv h).elim⟩ (.inr hN)

end Directions
