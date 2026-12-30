module

public import Addenda.Configurations.ThinEdgeShape

/-!
# Exact finite orders with odd as well as even defect
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals

variable {H' : ℕ}


theorem one_build (hn : 5≤n) (hh : 5≤h) (hm : m+h=2*n)
    (hs : 2*h≤n) (hd : h∣n) (ha : m<N) (hN : h∣N) :
    Realized n m (h+h%2) N := by
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hp : 2≤k := by
    by_contra! hv
    have := Nat.mul_le_mul_right h (show k≤1 by omega)
    omega
  have ht : m=(2*k-1)*h := by rw [Nat.sub_mul,mul_assoc,one_mul];omega
  have hc : Counts n m h k 0 := ⟨by omega,hp,by omega,ht,by omega⟩
  have hl : n≤k*(h+h%2) := by rw [hk];exact Nat.mul_le_mul_left _ (by omega)
  have hj : Even (h+h%2) := Nat.even_iff.mpr (by omega)
  obtain ⟨P,hc',he,hx,hm',hv,ho⟩ := hc.at_most hn (by omega) ha hN hl hj
  have hf : ¬FitsOrder P (lines P).card := fun hl' => by
    have := ho.min (by omega) hl';omega
  have hu := low_fits (i:=0) (by omega) he hx hf hh (by omega) (by omega)
  exact ⟨P,hc',he,hx,hm',hu.1,ho⟩

def plusOrders (n m h j N : ℕ) :=
  n≤m ∧ Even j ∧ 2≤j ∧
    ((N=m ∧ j+2*n≤2*m+2) ∨
      (m<N ∧ j=h+h%2 ∧ 2*h≤n ∧ h∣n ∧ h∣N))

theorem plus_needed (hn : 5≤P.card) (hx : Set.InjOn Complex.re ↑P)
    (hi : i+1<(lines P).card) (hh : 5≤h) (hm : (lines P).card+h=2*P.card)
    (hj : vacancies P i≤h+1) (ho : ExactOrder P N) :
    plusOrders P.card (lines P).card h (vacancies P i) N := by
  have hp : Regular P := ⟨(ho.fits.ellipse ho.1).general,hx⟩
  refine ⟨n_lower hp (by omega),even_vacancies hp i,vacancies_lower hp (by omega) i,?_⟩
  rcases (ho.fits.count ho.1).eq_or_lt with h'|h'
  · exact .inl ⟨h'.symm,Threshold.polygon_upper hp hn (by rw [h'];exact ho.fits) hi⟩
  exact .inr ⟨h',quantity hn hx hh hm hj ho h'⟩

theorem plus_build (hn : 5≤n) (hh : 5≤h) (hm : m+h=2*n)
    (hN : plusOrders n m h j N) : Realized n m j N := by
  rcases hN with ⟨hl,he,hj,⟨rfl,hq⟩|⟨ha,rfl,hk,hd,hN⟩⟩
  · obtain ⟨l,he⟩ := he
    rw [show j=2*(l-1+1) by omega]
    exact realized_polygon hn hl (by omega) (by omega)
  exact one_build hn hh hm hk hd ha hN

end Turn.Wheel

end Directions
