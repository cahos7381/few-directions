module

public import Addenda.Configurations.OddSpanCombine

/-!
# The complete minimum-order spectrum for two adjacent slopes with two vacant incidences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Span

theorem jamison_pair_spectrum (hn : 5≤n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P i=2 ∧ ExactOrder P N) ↔
    (if Even n then
       n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+4) ∧ (Even m → Even N)
     else if Odd N ∨ Odd m then
       n≤m ∧ m≤N ∧ m+7≤3*n ∧ (m=N ∨ 2*n≤m+3)
     else
       n≤m ∧ m≤N ∧ m+7≤3*n ∧
       ((N=m ∧ m+7<3*n) ∨
        (m<N ∧ 2*n≤m+2 ∧
          (m+7=3*n ∨ (2*(m-n+1)<N ∧ (N%4≠2 ∨ 4*(m-n+2)<N)))))) := by
  change _ ↔ Span.spectrum n m N
  rw [←spectrum_first hn]
  constructor
  · rintro ⟨P,i,rfl,hx,rfl,hv,ho⟩
    exact first_of_pair hn (ho.fits.ellipse ho.1) hx hv ho
  rintro ⟨P,hp,-,hx,hm,hv,ho⟩
  exact ⟨P,0,hp,hx,hm,hv,ho⟩

theorem jamison_pair_spectrum_first (hn : 5≤n) : Realized n m 2 N ↔ Span.spectrum n m N :=
  spectrum_first hn

theorem jamison_pair_maximum (hn : 5≤n) (hm : m+7=3*n) :
    Realized n m 2 N ↔ m≤N ∧ (Odd n → m<N) := by
  rcases Nat.even_or_odd n with he|he
  · have ha : Odd m := by rw [Nat.odd_iff];rw [Nat.even_iff] at he;omega
    rw [jamison_two_holes_odd hn (by omega) ha]
    have hl := Nat.not_odd_iff_even.mpr he
    exact ⟨fun h => ⟨h.1,fun hp => (hl hp).elim⟩,fun h => ⟨h.1,hm.le⟩⟩
  rw [top_iff hn he hm]
  exact ⟨fun h => ⟨h.le,fun _ => h⟩,fun h => h.2 he⟩

theorem jamison_pair_interior (hn : 5≤n) (ho : Odd n) (he : Even m) (hl : 2*n≤m+2)
    (hu : m+7<3*n) (hN : m<N) :
    Realized n m 2 N ↔
      Odd N ∨ (2*(m-n+1)<N ∧ (N%4≠2 ∨ 4*(m-n+2)<N)) :=
  interior_n hn ho he hl hu hN

theorem jamison_pair_shape {q e : ℕ} (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    (P.card=2*q+1 ∧ (lines P).card=4*q+2*e ∧ ExactOrder P N ∧
      ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) i=2) ↔
    ∃ (F : PlaneMap) (w : ℂ), P.image F=twinSet (w^2) (w^(2*e+3)) (q+1) q ∧
      IsPrimitiveRoot w N ∧ ((2*(q+e)+1:ℕ):ℝ)*(Real.pi-angle w)<Real.pi := by
  rw [←Rim.presentation]
  exact trim_shape hq ht hN

end Directions
