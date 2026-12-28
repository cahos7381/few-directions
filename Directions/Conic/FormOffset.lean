module

public import Directions.Conic.FormGap

/-!
# One or two unused powers bound the possible offsets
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


namespace Model
variable (o : Model A g c p q) (hs : Split g c p q)
include o hs

theorem unused (hj : 2*p-3<j) (hk : j≤p+q-1) : g^j∉innerRun g 1 p := by
  intro he
  obtain ⟨i,hi,hl,hh⟩ := mem_first.mp he
  apply (o.cross_long hs) (j-i) (by omega) (by omega)
  apply mul_left_cancel₀ (pow_ne_zero i o.nz)
  rw [←pow_add,Nat.add_sub_of_le (by omega : i≤j),mul_one,hh]

theorem extra_power (hc : c^2=g^r) (hj : 2*p-3<j) (hk : j≤p+q-1)
    (hr : r<j) (hl : j≤r+(2*q-3)) :
    g^j∈innerRun g c q \ innerRun g 1 p := by
  apply mem_sdiff.mpr
  refine ⟨mem_innerRun.mpr ⟨j-r,by omega,by omega,?_⟩,o.unused hs hj hk⟩
  rw [hc,←pow_add,Nat.add_sub_of_le hr.le]

theorem small_offset (hc : c^2=g^r) (hr : r<2*p-3) :
    r≤1 ∨ (p=q+1 ∧ r=2) := by
  have ha := o.len
  have hb := o.short
  have hl := o.lower
  have hu := o.upper
  have he := o.spare hs
  by_contra! h
  have h' : p=q+1 → 3≤r := by intro hp;have := h.2 hp;omega
  have h₁ := o.extra_power hs hc (j:=2*p-2) (by omega) (by omega) (by omega) (by omega)
  have h₂ := card_pos.mpr (show (innerRun g c q \ innerRun g 1 p).Nonempty from ⟨_,h₁⟩)
  have h₃ := o.extra_power hs hc (j:=2*p-1) (by omega) (by omega) (by omega) (by omega)
  have ht := card_le_one.mp (show (innerRun g c q \ innerRun g 1 p).card≤1 by omega) _ h₁ _ h₃
  have hm : g^1=1 := by
    apply mul_left_cancel₀ (pow_ne_zero (2*p-2) o.nz)
    rw [←pow_add,show 2*p-2+1=2*p-1 by omega,mul_one,ht]
  exact o.cross_long hs 1 (by omega) (by omega) hm

theorem first_out (hc : c^2*g∉innerRun g 1 p) :
    p=q ∧ c^2=g⁻¹ := by
  have ha := o.len
  have hb := o.short
  have hl := o.lower
  have hu := o.upper
  have he := o.spare hs
  have h₁ : c^2*g∈innerRun g c q \ innerRun g 1 p :=
    mem_sdiff.mpr ⟨mem_innerRun.mpr ⟨1,by omega,by omega,by rw [pow_one]⟩,hc⟩
  have h₂ := card_pos.mpr (show (innerRun g c q \ innerRun g 1 p).Nonempty from ⟨_,h₁⟩)
  have h₃ : c^2*g^2∈innerRun g 1 p := by
    by_contra hh
    have he' := card_le_one.mp (show (innerRun g c q \ innerRun g 1 p).card≤1 by omega) _
      h₁ _ (mem_sdiff.mpr ⟨mem_innerRun.mpr ⟨2,by omega,by omega,rfl⟩,hh⟩)
    have ht := mul_left_cancel₀ (pow_ne_zero 2 o.cnz) he'
    have hi := (o.cross_long hs).inj o.nz (i:=1) (j:=2) (by omega) (by omega) (by rwa [pow_one])
    omega
  obtain ⟨i,hi,hk,hj⟩ := mem_first.mp h₃
  have hv : c^2*g=g^(i-1) := by
    apply mul_right_cancel₀ o.nz
    rw [mul_assoc,←pow_two,←pow_succ,Nat.sub_add_cancel hi,hj]
  have hv' : i=1 := by
    by_contra h
    exact hc (mem_first.mpr ⟨i-1,by omega,by omega,hv.symm⟩)
  rw [hv',Nat.sub_self,pow_zero] at hv
  exact ⟨by omega,by rw [←mul_left_inj' o.nz,hv,inv_mul_cancel₀ o.nz]⟩

end Model

end Turn.Shapes

end Directions
