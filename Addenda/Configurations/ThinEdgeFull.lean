module

public import Addenda.Results.JamisonLayerClasses

/-!
# One unit of excess still leaves every regular layer complete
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


theorem full_at_one (hc : Counts n m H k r) (hm : m+h=2*n)
    (hl : n≤k*j) (hj : j≤h+1) : r=0 ∧ H=h ∧ n=k*h := by
  obtain ⟨_,hk,hs,_,he⟩ := hc
  have hh : H=h+2*r := by omega
  have ht : n≤k*h+k := by
    have hb := hl.trans (Nat.mul_le_mul_left _ hj)
    rwa [mul_add,mul_one] at hb
  rw [hh,mul_add,←mul_assoc,mul_comm k 2,mul_assoc] at hs
  have hn : r=0 := by
    by_contra! hv
    have h₁ := Nat.mul_le_mul_left k (show 1≤r by omega)
    have h₂ := Nat.mul_le_mul_right r hk
    omega
  rw [hn] at hs hh
  simp only [mul_zero,add_zero] at hs hh
  exact ⟨hn,hh,hs⟩

theorem counts_extra (hc : Counts n m H k r) (hm : m+h=2*n) (hh : 5≤h) :
    n+5≤m := by
  obtain ⟨_,hk,hs,ht,he⟩ := hc
  have hv := Nat.mul_le_mul_right H (show k+1≤2*k-1 by omega)
  rw [add_mul,one_mul] at hv
  omega

theorem low_fits (hn : 5≤P.card) (he : OnEllipse P)
    (hx : Set.InjOn Complex.re ↑P) (hf : ¬FitsOrder P (lines P).card)
    (hh : 5≤h) (hm : (lines P).card+h=2*P.card) (hj : vacancies P i≤h+1) :
    vacancies P i=h+h%2 ∧ LayerType P h := by
  obtain ⟨H,k,r,hc,-,ht⟩ := jamison_layer_stability hn he hx (by omega) hf
  have hn' := counts_extra hc hm hh
  have hi : i+1<(lines P).card := by
    unfold vacancies at hj
    obtain ⟨a,x,y,hp,-⟩ := exists_at (P:=P) (i:=i+1) (by omega)
    rw [←slope_count (P:=P) ⟨he.general,hx⟩]
    exact hp.bound
  obtain ⟨hl,_,ha⟩ := ht i hi
  obtain ⟨rfl,hH,hk⟩ := full_at_one hc hm hl hj
  subst H
  obtain ⟨F,g,hg,hd,hF⟩ := (ha (by omega)).full hk (by omega)
  have o : Stack g h k := ⟨hg,hd,hc.2.1,by omega⟩
  obtain ⟨hq,hg'⟩ := o.short (by omega : vacancies P i<2*h) ⟨P,F,i,hF,hx,rfl⟩
  have hv := Nat.even_iff.mp (even_vacancies (P:=P) ⟨he.general,hx⟩ i)
  exact ⟨by omega,k,g,o,hg',_,hF⟩

end Turn.Wheel

end Directions
