module

public import Addenda.Configurations.OddSpanMaximum

/-!
# Overlapping outer intervals have an odd relative exponent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

variable (o : Mark A g c q m N)
include o

theorem Mark.not_inside (h : c^2=g^k) (hk : k≤2) : False := by
  have hq := o.rows.short
  have hs : innerRun g c q⊆innerRun g 1 (q+1) := by
    intro x hx
    obtain ⟨i,hi,hl,rfl⟩ := mem_innerRun.mp hx
    exact mem_first.mpr ⟨k+i,by omega,by omega,by rw [h,pow_add]⟩
  have he := o.end_count
  rw [DoubleArc.ends,union_eq_left.mpr hs,innerRun,
    tile_size o.length o.rows.nz (by simpa using o.rows.nz) (by omega)] at he
  have := Nat.even_iff.mp o.even
  omega

theorem Mark.chooseFrame (ht : m+4<6*q) :
    ∃ (F : PlaneMap) (d : ℂ) (k : ℕ), Mark (A.image F) g d q m N ∧ d^2=g^k ∧ 3≤k ∧ k≤2*q-2 := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (mt o.separate.mp ht.ne)
  obtain ⟨i,hi,hu,rfl⟩ := mem_first.mp hz
  obtain ⟨j,hj,hv,h⟩ := mem_innerRun.mp hz'
  rcases le_or_gt j i with he|he
  · have hh : c^2=g^(i-j) := by
      apply mul_right_cancel₀ (pow_ne_zero j o.rows.nz)
      rw [h,←pow_add,Nat.sub_add_cancel he]
    have hl : 3≤ i-j := by_contra fun e => o.not_inside hh (by omega)
    exact ⟨AffineEquiv.refl ℝ ℂ,_,_,by rw [show A.image (AffineEquiv.refl ℝ ℂ)=A from image_id];exact o,hh,hl,by omega⟩
  obtain ⟨L,hL⟩ := o.reorient
  have hh : (c⁻¹*g)^2=g^(j-i+2) := by
    have ht' : c^2*g^(j-i)=1 := by
      apply mul_right_cancel₀ (pow_ne_zero i o.rows.nz)
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel he.le,h,one_mul]
    rw [mul_pow,inv_pow,pow_add,eq_inv_of_mul_eq_one_right ht']
  exact ⟨_,_,_,hL,hh,by omega,by omega⟩

theorem Mark.offset (h : c^2=g^k) (hl : 3≤k) (hu : k≤2*q-2) :
    k+4*q=m+3 ∧ Odd k ∧ Distinct g (k+2*q-3+1) ∧
    DoubleArc.ends g c (q+1) q=Shapes.tile g g (k+2*q-3) := by
  have hq := o.rows.short
  have he := merge (p:=q+1) h (by omega) hq (by omega) (by omega)
  have hd := o.stop (l:=k+2*q-3) (by omega) (by rw [he])
  have hm := o.end_count
  rw [he,tile_size hd o.rows.nz o.rows.nz (by omega)] at hm
  have hv := Nat.even_iff.mp o.even
  exact ⟨by omega,Nat.odd_iff.mpr (by omega),hd,he⟩

end Turn.Span

end Directions
