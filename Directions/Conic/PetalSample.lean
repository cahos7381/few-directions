module

public import Directions.Conic.PetalDensity

/-!
# Fixed direction counts for every pattern of deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


structure Sample (S : Finset ℂ) (g : ℂ) (h k r : ℕ) : Prop where
  gen : ‖g‖=1
  order : Distinct (g^h) (2*k)
  deep : 2≤k
  thick : 2*r+2<h
  inside : S⊆layers g h k
  size : S.card+r=k*h

namespace Sample
variable (o : Sample S g h k r)
include o

theorem hp : 0<h := by have := o.thick;omega

theorem gn : g≠0 := unit_ne o.gen

theorem unit : UnitSet S := fun _ hx => layers_unit o.hp o.gen _ (o.inside hx)

theorem left (hi : i<k) (hj : j<k) (hu : u∈roots h) :
    g^(i+j)*u∈products S := by
  let Z := fun z : ℂ => g^i*z
  let W := fun z : ℂ => g^j*(u/z)
  have he : (layers g h k).card=S.card+r := by
    rw [o.size,layers_size o.hp o.gn o.order (by omega)]
  refine find_pair (Z:=Z) (W:=W) (mul_right_injective₀ (pow_ne_zero i o.gn)).injOn ?_
    (fun z hz => mem_layers.mpr ⟨_,hi,z,hz,rfl⟩) ?_ ?_ o.inside he o.thick o.unit
  · intro x _ y _ ht
    apply inv_injective
    apply mul_left_cancel₀ (unit_ne (roots_unit o.hp hu))
    rw [←div_eq_mul_inv,←div_eq_mul_inv]
    exact mul_left_cancel₀ (pow_ne_zero j o.gn) ht
  · intro z hz
    refine mem_layers.mpr ⟨_,hj,u/z,?_,rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem_roots o.hp hu (inv_mem_roots o.hp hz)
  intro z hz
  unfold Z W
  rw [mul_mul_mul_comm,pow_add,mul_div_cancel₀ _ (unit_ne (roots_unit o.hp hz))]

theorem labels : products S=layers g h (2*k-1) := by
  have hk := o.deep
  refine Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨p,hp,q,hq,-,rfl⟩ := (mem_products o.unit).mp hz
    rw [←layers_mul o.hp (show 0<k by omega)]
    exact mul_mem_mul (o.inside hp) (o.inside hq)
  intro z hz
  obtain ⟨l,hl,u,hu,rfl⟩ := mem_layers.mp hz
  obtain ⟨i,hi,j,hj,rfl⟩ := middle_sum (show 0<k by omega) (show 0<k by omega) (show l<k+k-1 by omega)
  exact o.left hi hj hu

theorem count : (codes S).card=(2*k-1)*h := by
  rw [←prod_card,o.labels,layers_size o.hp o.gn o.order (by omega)]

end Sample

end Turn.Petals

end Directions
