module

public import Addenda.Angles.AngleGridFinite

/-!
# The denominator forced by a chain of ordered pairs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

def demand : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => demand (k+1)+2*demand k+2^(k+1)

def pulse : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => pulse (k+1)+2*pulse k

theorem demand_closed (n : ℕ) :
    9*(demand n:ℤ)=(3*(n:ℤ)+1)*2^n-(-1:ℤ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [demand]
  | one => norm_num [demand]
  | more n ih ih' =>
    rw [demand]
    push_cast
    simp only [pow_succ] at ih' ⊢
    push_cast at ih'
    linarith

theorem pulse_closed (n : ℕ) : 3*(pulse n:ℤ)=2^n-(-1:ℤ)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [pulse]
  | one => norm_num [pulse]
  | more n ih ih' =>
    rw [pulse]
    push_cast
    simp only [pow_succ] at ih' ⊢
    linarith

theorem demand_cost (hn : 0<n) : n*2^n<3*demand n := by
  have hb : (-1:ℤ)^n≤1 := by
    have h : |(-1:ℤ)^n|=1 := by simp [abs_pow]
    exact (le_abs_self _).trans h.le
  have hc : 1<(2:ℤ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  have hd := demand_closed n
  have h : (n:ℤ)*2^n<3*(demand n:ℤ) := by linarith
  exact_mod_cast h

theorem demand_pos (hn : 0<n) : 0<demand n := by have := demand_cost hn;omega

theorem demand_ahead (hn : 0<n) : ceilingSize (n-1)<demand n := by
  obtain _|k := n
  · omega
  obtain _|k := k
  · decide
  have hc := demand_cost (n:=k+1+1) (by omega)
  simp only [ceilingSize,Nat.add_sub_cancel,pow_succ] at hc ⊢
  have : 0<2^k := by positivity
  nlinarith [Nat.zero_le (k*2^k)]

end AngleGrid

end Directions
