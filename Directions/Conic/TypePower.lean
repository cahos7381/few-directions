module

public import Directions.Conic.TypeRotate

/-!
# Recovering the step from an affine equivalence after taking powers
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


theorem conj_unit (hw : ‖w‖=1) : conj w=w⁻¹ := by
  apply mul_left_cancel₀ (unit_ne hw)
  rw [unit_conj hw,mul_inv_cancel₀ (unit_ne hw)]

theorem Distinct.inv (hd : Distinct g n) : Distinct g⁻¹ n := by
  intro j hj ht
  rw [inv_pow,Ne,inv_eq_one]
  exact hd j hj ht

theorem step_power (hn : 3≤n) (hw : ‖w‖=1) (hg : ‖g‖=1)
    (hd : Distinct g (2*n-2)) (hv : Distinct w (2*n-2))
    (hs : UnitSet S) (ht : UnitSet T) (hc : 5≤S.card)
    (ha : S.image (·^e)=arc w n) (hb : T.image (·^e)=arc g n)
    (he : affineClass S=affineClass T) : w=g ∨ w=g⁻¹ := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hu (x : ℂ) (hx : x∈S) : ‖F x‖=1 := ht _ (by rw [←hF];exact mem_image_of_mem _ hx)
  have h₀ := fixed_centre F hc hs hu
  have hz : F 1≠0 := fun h => one_ne_zero (F.injective (h.trans h₀.symm))
  have hm (i : ℕ) (hi : i<n) : ∃ x : ℂ, x^e=w^i ∧ (F x)^e∈arc g n := by
    have hx : w^i∈S.image (·^e) := by rw [ha];exact mem_arc.mpr ⟨_,hi,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_image.mp hx
    exact ⟨x,h,by rw [←hb,←hF];exact mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  rcases Symmetry.orthogonal F h₀ hc hs hu with h|h
  · apply ratio_step hn hd (unit_ne hg) hv (pow_ne_zero e hz) (unit_ne hw)
    intro i hi
    obtain ⟨x,hx,hy⟩ := hm i hi
    rw [h,Symmetry.rotation_apply hz,mul_pow,hx] at hy
    exact hy
  have hr : w⁻¹=g ∨ w⁻¹=g⁻¹ := by
    apply ratio_step hn hd (unit_ne hg) hv.inv (pow_ne_zero e hz) (inv_ne_zero (unit_ne hw))
    intro i hi
    obtain ⟨x,hx,hy⟩ := hm i hi
    rw [h,Symmetry.reflection_apply hz,mul_pow,←map_pow (starRingEnd ℂ),hx,map_pow,conj_unit hw] at hy
    exact hy
  rcases hr with hr|hr
  · exact .inr (by rw [←hr,inv_inv])
  exact .inl (inv_injective hr)

end Turn.Shapes

end Directions
