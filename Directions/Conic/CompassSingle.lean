module

public import Directions.Conic.CompassWing

/-!
# Exactly two extrema tests for single runs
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


theorem wing_one (hn : 5≤n) (hg : ‖g‖=1) :
    Wing (g^(n-1)) g 1 s ↔ s=g^n ∨ s=g^(n-2) := by
  rw [Wing,←pow_add,←backward_pow hg (by omega),show n-1+1=n by omega,show n-1-1=n-2 by omega]

theorem wing_two (hn : 5≤n) (hg : ‖g‖=1) :
    Wing (g^(n-1)) g 2 s ↔ s=g^(n+1) ∨ s=g^(n-3) := by
  rw [Wing,←pow_add,←backward_pow hg (by omega),show n-1+2=n+1 by omega,show n-1-2=n-3 by omega]

theorem single_extrema (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Attained (arc g n) 2 ↔ High g (n-2) 1 ∨
      (n%2=0 ∧ High g (n-2) 2) ∨ (n%2=1 ∧ Low g (n-2)) := by
  have o := run_wraps hn hg hd
  rw [single_test hn hg hd]
  constructor
  · rintro ⟨s,t,h,⟨he,rfl,ht⟩|⟨he,hs,ht⟩⟩
    · have hh : Wing (g^(n-1)) g 1 t ∨ Wing (g^(n-1)) g 2 t := by
        rw [wing_one hn hg,wing_two hn hg];tauto
      rcases hh with hh|hh
      · exact .inl (o.of_wing (by omega) hh h)
      exact .inr (.inl ⟨he,o.of_wing (by omega) hh h⟩)
    have hw (x : ℂ) (hx : x=g^(n-2) ∨ x=g^(n-1) ∨ x=g^n) :
        x=g^(n-1) ∨ Wing (g^(n-1)) g 1 x := by rw [wing_one hn hg];tauto
    exact (o.three (by omega) h (hw _ hs) (hw _ ht)).imp_right (fun hl => .inr ⟨he,hl⟩)
  rintro (h|⟨he,h⟩|⟨he,h⟩)
  · refine ⟨_,_,o.maximum (by omega) (by omega) h,?_⟩
    rw [←pow_add,show n-1+1=n by omega]
    rcases (by omega : n%2=0 ∨ n%2=1) with he|he
    · exact .inl ⟨he,rfl,.inr (.inr (.inl rfl))⟩
    exact .inr ⟨he,.inr (.inl rfl),.inr (.inr rfl)⟩
  · refine ⟨_,_,o.maximum (by omega) (by omega) h,?_⟩
    rw [←pow_add,show n-1+2=n+1 by omega]
    exact .inl ⟨he,rfl,.inr (.inr (.inr rfl))⟩
  refine ⟨_,_,(o.minimum (by omega)).mpr h,?_⟩
  rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have hh : g^(n-1)*conj g=g^(n-2) := by
    simpa only [pow_one,show n-1-1=n-2 by omega] using
      (backward_pow hg (i:=1) (k:=n-1) (by omega)).symm
  rw [hh]
  exact .inr ⟨he,.inr (.inr rfl),.inl rfl⟩

end Turn.Shapes

end Directions
