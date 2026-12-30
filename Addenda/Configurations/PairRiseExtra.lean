module

public import Addenda.Configurations.PairRiseJoin

/-!
# Spectrum and small obstructions in the next numerical slice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


def extra (n m j N : ℕ) :=
  (j=2 ∧ 6≤n ∧ m≤N) ∨ (j=4 ∧ m≤N) ∨ (6≤j ∧ Wheel.plusOrders n m (j-1) j N)

theorem extra_needed (hn : 5≤P.card) (hx : Set.InjOn re ↑P) (hi : i+1<(lines P).card)
    (hu : (lines P).card+vacancies P i=2*P.card+1) (ho : ExactOrder P N) :
    extra P.card (lines P).card (vacancies P i) N := by
  have he := ho.fits.ellipse ho.1
  have hP : Regular P := ⟨he.general,hx⟩
  have hl := ho.fits.count ho.1
  obtain ⟨hj,hv,-⟩ := valid hn hP hi
  by_cases ht : vacancies P i=2
  · have := rail_limit hP he hn ht
    exact .inl ⟨ht,by omega,hl⟩
  by_cases hg : vacancies P i=4
  · exact .inr (.inl ⟨hg,hl⟩)
  obtain ⟨r,hr⟩ := hj
  exact .inr (.inr ⟨by omega,Wheel.plus_needed hn hx hi (by omega) (by omega) (by omega) ho⟩)

theorem extra_build (hn : 5≤n) (hu : m+j=2*n+1) (h : extra n m j N) :
    Realized n m j N := by
  rcases h with ⟨rfl,hl,hN⟩|⟨rfl,hN⟩|⟨hj,ha⟩
  · exact odd_build hn (by omega) (by omega) ⟨n-1,by omega⟩ hN
  · rw [show m=2*n-3 by omega] at hN ⊢
    exact single_all hn hN ⟨2,rfl⟩ (by omega) (by omega)
  exact Wheel.plus_build hn (by omega) (by omega) ha

def missed (n j : ℕ) :=
  (j=2 ∧ 6≤n) ∨ j=4 ∨ (6≤j ∧ Even j ∧ 2*(j-1)≤n ∧ j-1∣n)

theorem missed_needed (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn re ↑P)
    (hu : (lines P).card+vacancies P i=2*P.card+1)
    (hf : ¬FitsOrder P (lines P).card) : missed P.card (vacancies P i) := by
  have hP : Regular P := ⟨he.general,hx⟩
  have hj := even_vacancies hP i
  have hv := vacancies_lower hP (by omega) i
  by_cases ht : vacancies P i=2
  · have := rail_limit hP he hn ht
    exact .inl ⟨ht,by omega⟩
  by_cases hg : vacancies P i=4
  · exact .inr (.inl hg)
  have hl : 6≤vacancies P i := by obtain ⟨r,hr⟩ := hj;omega
  obtain ⟨-,k,g,o,-,F,hF⟩ := Wheel.low_fits (i:=i) (h:=vacancies P i-1) hn he hx hf
    (by omega) (by omega) (by omega)
  have hs := (o.record hF).1
  exact .inr (.inr ⟨hl,hj,(Nat.mul_le_mul_right _ o.width).trans hs.ge,
    ⟨k,by rw [hs,mul_comm]⟩⟩)

theorem missed_build (hn : 5≤n) (hu : m+j=2*n+1) (h : missed n j) :
    m<2*n ∧ Realized n m j (2*n) := by
  rcases h with ⟨rfl,ha⟩|rfl|⟨hj,he,hk,hd⟩
  · exact ⟨by omega,extra_build hn hu (.inl ⟨rfl,ha,by omega⟩)⟩
  · exact ⟨by omega,extra_build hn hu (.inr (.inl ⟨rfl,by omega⟩))⟩
  have hb : j=j-1+(j-1)%2 := by obtain ⟨r,hr⟩ := he;omega
  exact ⟨by omega,extra_build hn hu (.inr (.inr ⟨hj,by omega,he,by omega,.inr
    ⟨by omega,hb,hk,hd,dvd_mul_of_dvd_right hd _⟩⟩))⟩

end Turn.Rise

end Directions
