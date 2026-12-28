module

public import Directions.Conic.FormBands

/-!
# A common budget for the three label intervals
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


structure Budget (R : Finset ℂ) (g c : ℂ) (p q : ℕ) : Prop where
  left : innerRun g 1 p⊆R
  middle : tile g c (p+q-1)⊆R
  right : innerRun g c q⊆R
  size : R.card+3≤2*(p+q)

theorem Model.budget (o : Model A g c p q) : Budget (products A) g c p q := by
  have hl := o.len
  have hs := o.short
  refine ⟨inner_label o.unit (by omega) (fun j hj => by
    rw [one_mul];exact o.first (mem_arc.mpr ⟨j,hj,rfl⟩)) o.simple.1 one_ne_zero,?_,
    inner_label o.unit hs (fun _ hj => o.second hj) o.simple.2.1 o.cnz,o.bound⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
  obtain ⟨j,hj,k,hk,rfl⟩ := middle_sum (by omega : 0<p) (by omega : 0<q) hi
  apply (mem_products o.unit).mpr
  exact ⟨_,o.first (mem_arc.mpr ⟨j,hj,rfl⟩),_,o.second hk,o.apart hj hk,
    by rw [pow_add,mul_left_comm]⟩

theorem Budget.reverse (b : Budget R g c p q) (hc : c≠0) :
    Budget (R.image ((c⁻¹)^2 * ·)) g c⁻¹ q p := by
  have hu : c⁻¹^2*c^2=1 := by rw [←mul_pow,inv_mul_cancel₀ hc,one_pow]
  refine ⟨?_,?_,?_,by rw [card_image_of_injective _
    (mul_right_injective₀ (pow_ne_zero _ (inv_ne_zero hc))),add_comm q];exact b.size⟩
  · intro x hx
    obtain ⟨i,hi,hl,rfl⟩ := mem_first.mp hx
    exact mem_image.mpr ⟨_,b.right (mem_innerRun.mpr ⟨i,hi,hl,rfl⟩),by
      rw [←mul_assoc,hu,one_mul]⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_tile.mp hx
    exact mem_image.mpr ⟨_,b.middle (mem_tile.mpr ⟨i,by omega,rfl⟩),by
      rw [pow_two,mul_assoc,inv_mul_cancel_left₀ hc]⟩
  intro x hx
  obtain ⟨i,hi,hl,rfl⟩ := mem_innerRun.mp hx
  exact mem_image.mpr ⟨_,b.left (mem_first.mpr ⟨i,hi,hl,rfl⟩),rfl⟩

end Turn.Shapes

end Directions
