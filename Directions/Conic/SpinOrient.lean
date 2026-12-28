module

public import Directions.Conic.SpinGenerator

/-!
# Aligning a prescribed pair of successive chord labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

structure Align (h : ℕ) (Q : Finset ℂ) (F : PlaneMap) (a b : ℝ) (r : ℕ)
    (w : ℂ) (L : PlaneMap) : Prop extends Scale h Q F a b where
  power : w^2∈roots h
  map : ∀ x, L x=w*F x
  first : w^2*(label F a : ℂ)=(jump F a b)^r

theorem Scale.align (f : Scale h Q F a b) (r : ℕ) : ∃ w L, Align h Q F a b r w L := by
  have hz : (jump F a b)^r∈roots h := by
    rw [mem_roots f.pos,←pow_mul,mul_comm,pow_mul,f.primitive.pow_eq_one,one_pow]
  have hs := f.label_root (at_iff.mp f.fst).1
  let z := (jump F a b)^r/(label F a : ℂ)
  have hnz : z≠0 := div_ne_zero (unit_ne (roots_unit f.pos hz)) (label F a).ne_zero
  let w := cexp (Complex.log z/2)
  have hw : w^2=(jump F a b)^r/(label F a : ℂ) := by
    rw [show w^2=cexp (Complex.log z) by
      rw [pow_two,show w=cexp (Complex.log z/2) from rfl,←exp_add,add_halves],exp_log hnz]
  have ht : w^2∈roots h := by
    rw [hw,div_eq_mul_inv]
    exact mul_mem_roots f.pos hz (inv_mem_roots f.pos hs)
  have hn : w≠0 := fun he => unit_ne (roots_unit f.pos ht) (by simp [he])
  refine ⟨w,F.trans (multiplyBy w hn),f,ht,fun _ => rfl,?_⟩
  rw [hw,div_mul_cancel₀ _ (label F a).ne_zero]

namespace Align
variable (f : Align h Q F a b r w L)
include f

theorem second : w^2*(label F b : ℂ)=jump F a b^(r+1) := by
  rw [pow_succ _ r,←f.first,jump,Units.val_div_eq_div_val,mul_assoc,
    mul_div_cancel₀ _ (label F a).ne_zero]

theorem root (hx : L x∈roots h) : F x∈roots (2*h) := by
  have hh := enlarged f.pos hx
  have ht : w∈roots (2*h) := by
    rw [mem_roots (by have := f.pos;omega),pow_mul]
    exact (mem_roots f.pos).mp f.power
  rw [f.map] at hh
  have hz := mul_mem_roots (by have := f.pos;omega) (inv_mem_roots (by have := f.pos;omega) ht) hh
  rwa [inv_mul_cancel_left₀ (unit_ne (roots_unit (by have := f.pos;omega) ht))] at hz

end Align

end Turn

end Directions
