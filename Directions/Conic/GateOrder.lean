module

public import Directions.Conic.GateSlope

/-!
# The selected product labels give exactly the first two slopes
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

namespace Cut
variable {d : ℝ} (o : Cut A s t w d a F)
include o

theorem sep : Set.InjOn Complex.re ↑(A.image F) := by
  intro p hp q hq he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  by_contra hn
  exact (o.calculate hx hy (fun e => hn (by rw [e]))).1 (by rw [sub_re,he,sub_self])

theorem reg : Regular (A.image F) := by
  have he : OnEllipse (A.image F) := by
    refine ⟨F.symm,fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [AffineEquiv.symm_apply_apply];exact o.unit _ hx
  exact ⟨he.general,o.sep⟩

theorem forward (hz : z∈products A) : scale s d a z∈slopeSet (A.image F) ∧
    (label F.symm (scale s d a z) : ℂ)=z := by
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := (mem_products o.unit).mp hz
  have hi := mem_image_of_mem F hx
  have hj := mem_image_of_mem F hy
  have hv : F x≠F y := fun e => hn (F.injective e)
  rw [←(o.calculate hx hy hn).2]
  have h : Edge (A.image F) (tick (A.image F) (F x) (F y)) (F x) (F y) := ⟨hi,hj,hv,rfl⟩
  refine ⟨h.mem,?_⟩
  rw [product_label o.reg hi hj hv (by simp [o.unit _ hx]) (by simp [o.unit _ hy])]
  simp

theorem backward (hb : b∈slopeSet (A.image F)) :
    ∃ z∈products A, scale s d a z=b := by
  obtain ⟨p,hp,q,hq,hn,rfl⟩ := from_slope hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  have he : x≠y := fun e => hn (by rw [e])
  exact ⟨_,(mem_products o.unit).mpr ⟨x,hx,y,hy,he,rfl⟩,(o.calculate hx hy he).2.symm⟩

theorem positive (hz : z∈products A) (hne : z≠s) : 0<scale s d a z := by
  rw [scale,ite_eq_right hne]
  exact one_div_pos.mpr (sub_pos.mpr (o.bound _ hz))

theorem slopes (hb : b∈slopeSet (A.image F)) :
    b=0 ∨ scale s d a t≤b := by
  obtain ⟨z,hz,rfl⟩ := o.backward hb
  by_cases e : z=s
  · exact .inl (by simp [scale,e])
  by_cases f : z=t
  · exact .inr (by rw [f])
  right
  rw [scale,scale,ite_eq_right o.ne.symm,ite_eq_right e]
  exact (one_div_lt_one_div_of_lt (sub_pos.mpr (o.bound z hz))
    (sub_lt_sub_left (o.outer z hz e f) a)).le

end Cut

end Turn.Shapes

end Directions
