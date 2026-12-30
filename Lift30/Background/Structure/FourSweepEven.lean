module

public import Lift30.Background.Structure.FourSweepRange

/-!
# All interior even vacancy parameters at the four-direction deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


theorem even_family (hn : 5≤n) (he : Even n) (hj : Even j) (hl : 2≤j) (ht : j+6≤2*n) :
    Realized n (2*n-4) j N ↔ 2*n-4≤N ∧ Even N := by
  constructor
  · rintro ⟨P,rfl,-,-,hm,-,ho⟩
    rcases necessary hn (by omega) ho with h|⟨h,hv,-⟩
    · exact ⟨by omega,Nat.even_iff.mpr (by omega)⟩
    exact ⟨by omega,hv⟩
  rintro ⟨hh,hv⟩
  by_cases ha : N=2*n-4
  · subst N
    obtain ⟨k,hk⟩ := hj
    rw [show j=2*(k-1+1) by omega]
    exact realized_polygon hn (by omega) (by omega) (by omega)
  have := Nat.even_iff.mp hv
  exact opposite_realized hn he (by omega) hv hj hl ht

theorem odd_reduction (hn : 5≤P.card) (hodd : Odd P.card) (hx : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+4=2*P.card) (hv : vacancies P i≤4) (he : ExactOrder P N) :
    N+4=2*P.card ∨ N+2=2*P.card := by
  by_cases hf : FitsOrder P (lines P).card
  · have := he.min (by omega) hf
    have := he.fits.count he.1
    exact .inl (by omega)
  rcases central_or_close hn (he.fits.ellipse he.1) hx hm hv hf with ⟨h,-⟩|ho
  · exact (Nat.not_even_iff_odd.mpr hodd h).elim
  have := he.min ho.1 ho.fits
  have := ho.min he.1 he.fits
  exact .inr (by omega)

end Turn.Critical

end Directions
