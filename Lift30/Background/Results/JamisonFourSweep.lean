module

public import Lift30.Background.Structure.FourSweepEven

/-!
# A vacancy bound with two omitted square labels and an antipodal dichotomy
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Critical

/-- The complete layers in the missing-square branch cannot circulate under
the adjacent step. In particular, a nontrivial multilayer stabilizer costs at
least its own order in unmatched endpoints. -/
theorem jamison_missing_losses {A H X : Finset ℂˣ} (o : Shell A H X) (hh : 2<H.card)
    (hp : H.card<X.card) (hP : Regular P) (he : P.image F=coords A)
    (hi : i+1<(lines P).card) : 6≤H.card ∧ H.card≤vacancies P i :=
  ⟨o.six hh,o.budget hh hp hP he hi⟩

/-- In the four-vacancy case every exception either has a centre of symmetry
or fits a polygon of least order exactly two above the number of directions. -/
theorem jamison_four_central (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (hf : ¬FitsOrder P (lines P).card) :
    (Even P.card ∧ ∃ z : ℂ, ∀ x∈P, 2*z-x∈P) ∨ ExactOrder P (2*P.card-2) :=
  central_or_close hn he hx hm hv hf

theorem jamison_even_four_family (hn : 5≤n) (he : Even n)
    (hj : Even j) (hl : 2≤j) (ht : j+6≤2*n) :
    (∃ (P : Finset ℂ) (i : ℕ), P.card=n ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=2*n-4 ∧ vacancies P i=j ∧ ExactOrder P N) ↔ 2*n-4≤N ∧ Even N := by
  constructor
  · rintro ⟨P,i,rfl,-,hm,-,ho⟩
    rcases Critical.necessary hn (by omega) ho with h|⟨h,hv,-⟩
    · exact ⟨by omega,Nat.even_iff.mpr (by omega)⟩
    exact ⟨by omega,hv⟩
  intro h
  obtain ⟨P,hp,-,hx,hm,hv,ho⟩ := (even_family hn he hj hl ht).mpr h
  exact ⟨P,0,hp,hx,hm,hv,ho⟩

theorem jamison_odd_four_reduction (hn : 5≤P.card) (hodd : Odd P.card)
    (hx : Set.InjOn Complex.re ↑P) (hm : (lines P).card+4=2*P.card)
    (hv : vacancies P i≤4) (he : ExactOrder P N) : N+4=2*P.card ∨ N+2=2*P.card :=
  Critical.odd_reduction hn hodd hx hm hv he

end Directions
