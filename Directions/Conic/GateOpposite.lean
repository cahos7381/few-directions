module

public import Directions.Conic.GateTwin

/-!
# Excluding all antipodal label pairs for the double arc
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem two_signs (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hr : 1≤r) (hl : r≤2*((n+1)/2)-3) :
    g^r∈products (doubleArc g n) ∧ -g^r∈products (doubleArc g n) := by
  rw [paired_list hn hg hd,paired_list hn hg hd]
  exact ⟨.inl ⟨r,hr,hl,rfl⟩,.inr ⟨r,by omega,rfl⟩⟩

theorem double_anti (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hs : s∈products (doubleArc g n)) (ht : -s∈products (doubleArc g n)) :
    ¬Near (products (doubleArc g n)) s (-s) := by
  have hu : UnitSet (products (doubleArc g n)) := prod_unit (paired_unit hg)
  have h₁ := two_signs hn hg hd (r:=1) (by omega) (by omega)
  have h₂ := two_signs hn hg hd (r:=2) (by omega) (by omega)
  have he : g^2≠g^1 := fun e => by
    have := hd.weaken.inj (unit_ne hg) (by omega) (by omega) e
    omega
  have hh : g^2≠-(g^1) := by
    rw [←neg_one_mul];exact hd.sign (unit_ne hg) (by omega) (by omega)
  by_cases h : g^1=s
  · exact anti_stop hu hs ht h₂.1 h₂.2 (by rwa [←h]) (by rwa [←h])
  by_cases e : g^1=-s
  · exact anti_stop hu hs ht h₂.1 h₂.2 (by rw [e,neg_neg] at hh;exact hh) (by rwa [←e])
  exact anti_stop hu hs ht h₁.1 h₁.2 h e

end Turn.Shapes

end Directions
