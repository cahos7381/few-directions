module

public import Directions.Conic.CompassOuter

/-!
# A specific adjacent pair throughout the allowed paired window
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

open Real (pi)
variable {α β δ : ℝ}

theorem double_witness (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1))
    (hp : p=(n+1)/2) (hh : ((p-1:ℕ):ℝ)*angle g<pi) :
    Attained (doubleArc g n) 2 := by
  obtain ⟨o,o'⟩ := double_bands hn hg hd hp
  have hz := unit_ne hg
  have h₁ : -(g^(p-1))*conj g= -(g^(p-2)) := by
    rw [neg_mul]
    congr 1
    simpa only [pow_one,show p-1-1=p-2 by omega] using
      (backward_pow hg (i:=1) (k:=p-1) (by omega)).symm
  have ht : -(g^(p-2))∈products (doubleArc g n) := by
    rw [←h₁]
    simpa only [pow_one] using o'.neg 1 (by omega)
  have he : -(g^(p-1))≠ -(g^(p-2)) := by
    intro h
    have := hd.weaken.inj hz (by omega) (by omega) (neg_inj.mp h)
    omega
  apply (double_test hn hg hd).mpr
  refine ⟨_,_,near_of_max o.unit o'.mid ht he ?_,?_⟩
  · intro z hz' h
    rw [←h₁,mul_div_cancel_left₀ _ o'.nz,conj_re]
    exact double_compare hn hg hd hp hh hz' h
  refine ⟨?_,?_⟩
  · rw [neg_neg]
    exact fun e => hd.sign hz (i:=p-1) (j:=p-2) (by omega) (by omega) (by rw [neg_one_mul,e])
  by_cases h : n%2=0
  · rw [show p=n/2 by omega]
    exact .inl ⟨h,.inl rfl,.inl rfl⟩
  rw [show p-1=n/2 by omega,show p-2=n/2-1 by omega]
  exact .inr ⟨by omega,.inr (.inl rfl),.inl rfl⟩

end Turn.Shapes

end Directions
