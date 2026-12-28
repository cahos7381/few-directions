module

public import Directions.Conic.CompassLow

/-!
# The label interval of a single run is symmetric about its middle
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


theorem backward_pow (hg : ‖g‖=1) (hi : i≤k) :
    g^(k-i)=g^k*conj (g^i) := by
  rw [←Symmetry.reflection_apply (pow_ne_zero _ (unit_ne hg)),flip hg hi]

theorem strip_cover (hg : ‖g‖=1) (hr : r≤k+l) (hl : k≤r+l) :
    ∃ i, i≤l ∧ (g^r=g^k*g^i ∨ g^r=g^k*conj (g^i)) := by
  by_cases h : k≤r
  · exact ⟨r-k,by omega,.inl (by rw [←pow_add,Nat.add_sub_of_le h])⟩
  exact ⟨k-r,by omega,.inr (by rw [←backward_pow hg (by omega),show k-(k-r)=r by omega])⟩

theorem run_wraps (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Wraps (products (arc g n)) (g^(n-1)) g (n-2) := by
  refine ⟨⟨prod_unit (single_unit hg),hg,fun i hi hl => hd i hi (by omega),?_,?_⟩,?_⟩
  · intro i hi
    rw [single_labels hg hd (by omega),←pow_add]
    exact mem_first.mpr ⟨_,by omega,by omega,rfl⟩
  · intro i hi
    rw [single_labels hg hd (by omega),←backward_pow hg (by omega)]
    exact mem_first.mpr ⟨_,by omega,by omega,rfl⟩
  intro z hz
  rw [single_labels hg hd (by omega)] at hz
  obtain ⟨r,hr,hl,rfl⟩ := mem_first.mp hz
  exact strip_cover hg (by omega) (by omega)

end Turn.Shapes

end Directions
