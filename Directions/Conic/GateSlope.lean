module

public import Directions.Conic.GateSetup

/-!
# A separating affine chart ranking the pole first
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

theorem label_of (hx : x∈A) (hy : y∈A) (hn : x≠y) :
    code (w*(y-x))=-(x*y/s) := by
  rw [code_mul,code_unit o.pole,o.square,code_chord (o.unit _ hy) (o.unit _ hx) hn.symm,
    mul_neg,div_eq_mul_inv,mul_comm y,mul_comm]

theorem calculate (hx : x∈A) (hy : y∈A) (hn : x≠y) :
    (F y-F x).re≠0 ∧ slope (F x) (F y)=scale s d a (x*y) := by
  let z := w*(y-x)
  have h₁ : (F y-F x).re=a*z.re-d*z.im := by
    rw [sub_re,o.hor,o.hor]
    dsimp [z];rw [mul_sub,sub_re,sub_im];ring
  have h₂ : (F y-F x).im=z.re := by rw [sub_im,o.ver,o.ver,←sub_re,←mul_sub]
  have hz : z≠0 := mul_ne_zero (unit_ne o.pole) (sub_ne_zero.mpr hn.symm)
  have he : z.re=0 ↔ x*y=s := by
    rw [←code_eq_neg_one_iff hz,o.label_of hx hy hn,neg_inj,div_eq_one_iff_eq
      (unit_ne (prod_unit o.unit _ o.fst))]
  have h (h : a*z.re-d*z.im≠0) :
      slope (F x) (F y)=z.re/(a*z.re-d*z.im) := by
    rw [slope,chart_slope (by rwa [h₁]),h₁,h₂]
  rw [h₁,scale]
  split
  next e =>
    have hr := he.mpr e
    have hi : z.im≠0 := fun h => hz (Complex.ext hr h)
    have hv : a*z.re-d*z.im≠0 := by rw [hr,mul_zero,zero_sub];exact neg_ne_zero.mpr (mul_ne_zero o.sign hi)
    exact ⟨hv,by rw [h hv,hr,zero_div]⟩
  next e =>
    have hr := mt he.mp e
    have hc : height s (x*y)=z.im/z.re := by
      rw [height,←o.label_of hx hy hn,chart_slope hr]
    have hm := o.bound (x*y) ((mem_products o.unit).mpr ⟨x,hx,y,hy,hn,rfl⟩)
    have hh : a*z.re-d*z.im=(a-d*height s (x*y))*z.re := by rw [hc];field_simp
    have hv : a*z.re-d*z.im≠0 := hh.symm ▸ mul_ne_zero (sub_pos.mpr hm).ne' hr
    exact ⟨hv,by rw [h hv,hh];field_simp⟩

end Cut

end Turn.Shapes

end Directions
