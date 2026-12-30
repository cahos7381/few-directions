module

public import Addenda.Configurations.OddSpanAngle

/-!
# Normal form for the nonsaturated interior of the even spectrum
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

def trim (w : ℂ) (q a : ℕ) := twinSet (w^2) (w^(2*a+3)) (q+1) q

def admissibleStep (w : ℂ) (r N : ℕ) : Prop :=
  IsPrimitiveRoot w N ∧ ((2*r+1:ℕ):ℝ)*(pi-angle w)<pi

def validOrder (r N : ℕ) : Prop :=
  4*r<N ∧ (N%4≠2 ∨ 4*(2*r+1)<N)

theorem trim_form (o : Mark A g c q m N) (hm : m=4*q+2*e) (hs : m+4<6*q)
    :
    (Even N → 4*(q+e)<N) ∧ ∃ (F : PlaneMap) (w : ℂ),
      A.image F=trim w q e ∧ admissibleStep w (q+e) N := by
  have hq := o.rows.short
  obtain ⟨F,d,k,hd,hk,h₁,h₂⟩ := o.chooseFrame hs
  obtain ⟨hl,ho,hv,hg⟩ := hd.offset hk h₁ h₂
  obtain ⟨w,hw,hc⟩ := recover hd.rows.nz hk ho
  have hp := hd.least.1
  have ht := hd.root hw hc ho
  have hn := o.strict
  have ht' : Even N → 4*(q+e)<N := fun h => by have := longer hv hw ht hp h;omega
  have ha' := hd.window (ht.norm'_eq_one hp.ne') (large_step ht (by omega))
    hw hc h₁ rfl (Nat.even_iff.mpr (by omega)) hg
  rw [show k+2*q-3=2*(q+e) by omega] at ha'
  exact ⟨ht',F,w,by rw [hd.rows.runs,trim,hw,show 2*e+3=k by omega,hc],ht,ha'⟩

theorem interior_need (h : Realized (2*q+1) (4*q+2*e) 2 N) (hq : 3≤q)
    (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) (hn : Even N) :
    validOrder (q+e) N := by
  obtain ⟨A,g,c,o⟩ := mark_of (by omega) h rfl (Nat.even_iff.mpr (by omega)) (.inl hN)
  obtain ⟨hl,F,w,-,hw,ha⟩ := trim_form o (e:=e) rfl (by omega)
  obtain ⟨i,hi,-⟩ := hole_get (by omega : 3≤q+e) (hl hn) hw ha
  exact ⟨hl hn,(hole_exists (by omega) (hl hn)).mp ⟨i,hi⟩⟩

theorem interior_get (hq : 3≤q) (hN : 4*q+2*e<N) (hn : Odd N ∨ validOrder (q+e) N) :
    (holeKeys (q+e) N).Nonempty := by
  rcases hn with hn|⟨hl,h⟩
  · rw [Nat.odd_iff] at hn
    have ht : N-2*(N/2)=1 := by omega
    refine ⟨N/2,hole_key.mpr ⟨by omega,by omega,?_,by rw [ht];omega⟩⟩
    have hc := (Nat.coprime_add_mul_right_right (N/2) 1 2).mpr (Nat.coprime_one_right _)
    rwa [show 1+2*(N/2)=N by omega] at hc
  exact (hole_exists (by omega) hl).mpr h

theorem step_of_key (hN : 0<N) (hi : i∈holeKeys r N) :
    admissibleStep (Margin.base N^i) r N := by
  obtain ⟨-,hl,hp,ht⟩ := hole_key.mp hi
  exact ⟨((base_prim hN).pow_iff_coprime hN i).mpr hp,(integer_odd hN hl.le).mpr ht⟩

end Turn.Span

end Directions
