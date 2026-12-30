module

public import Lift30.Background.Rigidity.CloseSharpBuild

/-!
# The least-order spectrum with four vacancies and two n minus four directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


def fourOrders (n N : ℕ) :=
    (Even n ∧ 2*n-4≤N ∧ Even N) ∨ (Odd n ∧ (N=2*n-4 ∨ (n%6=1 ∧ N=2*n-2)))

theorem four_required (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card=2*P.card-4) (hv : vacancies P i=4)
    (ho : ExactOrder P N) : fourOrders P.card N := by
  rcases Nat.even_or_odd P.card with h|h
  · exact .inl ⟨h,(jamison_even_four_family (n:=P.card) (j:=4) hn h
      (by decide) (by decide) (by omega)).mp ⟨P,i,rfl,hx,hm,hv,ho⟩⟩
  refine .inr ⟨h,?_⟩
  by_cases hf : FitsOrder P (lines P).card
  · have := ho.min (by omega) hf
    have := ho.fits.count ho.1
    exact .inl (by omega)
  obtain ⟨-,hc,he⟩ := odd_close hn (ho.fits.ellipse ho.1) h hx (by omega) hv.le hf
  have := ho.min he.1 he.fits
  have := he.min ho.1 ho.fits
  exact .inr ⟨hc,by omega⟩

theorem four_witness (hn : 5≤n) (h : fourOrders n N) : Realized n (2*n-4) 4 N := by
  rcases h with ⟨he,hv⟩|⟨-,rfl|⟨hm,rfl⟩⟩
  · exact (Critical.even_family hn he (by decide) (by decide) (by omega)).mpr hv
  · exact Critical.four_same hn
  exact four_close hn (by omega)

end Turn.Rim

end Directions
