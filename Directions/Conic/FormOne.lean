module

public import Directions.Conic.FormForce

/-!
# The exact products and polygon orders for a single run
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


theorem single_unit (hg : ‖g‖=1) : UnitSet (arc g n) := by
  intro x hx
  obtain ⟨i,-,rfl⟩ := mem_arc.mp hx
  rw [norm_pow,hg,one_pow]

theorem single_labels (hu : ‖g‖=1) (hd : Distinct g (2*n-2)) (hn : 2≤n) :
    products (arc g n)=innerRun g 1 n := by
  have ha : UnitSet (arc g n) := single_unit hu
  apply Subset.antisymm _ (inner_label ha hn (fun j hj => by
    rw [one_mul];exact mem_arc.mpr ⟨j,hj,rfl⟩) (hd.card (unit_ne hu) (by omega)) one_ne_zero)
  intro x hx
  obtain ⟨y,hy,z,hz,he,rfl⟩ := (mem_products ha).mp hx
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hz
  have hij : i≠j := fun h => he (by rw [h])
  exact mem_first.mpr ⟨i+j,by omega,by omega,pow_add ..⟩

theorem single_order (hn : 5≤P.card) (hu : ‖g‖=1)
    (ha : P.image F=arc g P.card) (hm : 0<m) :
    FitsOrder P m ↔ g^m=1 := by
  constructor
  · intro h
    have h' : UnitSet (P.image F) := by rw [ha];exact single_unit hu
    have ho : 1∈P.image F := by rw [ha];exact mem_arc.mpr ⟨0,by omega,pow_zero _⟩
    have hg : g∈P.image F := by rw [ha];exact mem_arc.mpr ⟨1,by omega,pow_one _⟩
    exact (mem_roots hm).mp (h.normal hm hn h' ho hg)
  intro hg
  refine ⟨F,?_⟩
  rw [ha]
  intro x hx
  obtain ⟨j,-,rfl⟩ := mem_arc.mp hx
  exact power_root hm hg _

theorem Single.data (hs : Single P) (hn : 5≤P.card) :
    (lines P).card+3=2*P.card ∧ ∀ m, 0<m → FitsOrder P m → 2*P.card≤m+2 := by
  obtain ⟨F,g,hu,hd,ha⟩ := hs
  constructor
  · rw [card_lines,←card_codes_affine F,←prod_card,ha,single_labels hu hd (by omega),
      innerRun,tile_size hd (unit_ne hu) (by simpa using unit_ne hu) (by omega)]
    omega
  intro m hm h
  by_contra! hx
  exact hd m hm (by omega) ((single_order hn hu ha hm).mp h)

end Turn.Shapes

end Directions
