module

public import Addenda.Angles.AngleGridDemand

/-!
# A closed chain with equal positive margins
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

def jump (n : ℕ) : ℤ := (-1)^n

def margin (n : ℕ) : ℝ := 1/(demand n:ℝ)

def wave (n k : ℕ) : ℝ :=
  ((demand k:ℝ)*margin n+3*(jump n:ℝ)*(pulse k:ℝ))/2^k

theorem wave_zero (n : ℕ) : wave n 0=0 := by simp [wave,demand,pulse]

theorem wave_last (hn : 0<n) : wave n n=(jump n:ℝ) := by
  have h1 := pulse_closed n
  have h2 : 3*(pulse n:ℝ)=2^n-(jump n:ℝ) := by unfold jump; exact_mod_cast h1
  have h3 : (jump n:ℝ)^2=1 := by
    simp only [jump,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num
  have hd : (demand n:ℝ)≠0 := by exact_mod_cast (demand_pos hn).ne'
  have hm : (demand n:ℝ)*margin n=1 := by unfold margin;field_simp
  rw [wave,hm,div_eq_iff (by positivity : (2:ℝ)^n≠0)]
  linear_combination (jump n:ℝ)*h2 - h3

theorem margin_pos (hn : 0<n) : 0<margin n := by
  have := demand_pos hn
  unfold margin;positivity

theorem wave_first (n : ℕ) : 2*wave n 1=margin n+((3*jump n:ℤ):ℝ) := by
  simp [wave,demand,pulse];ring

theorem wave_step (n k : ℕ) :
    2*wave n (k+2)=wave n (k+1)+wave n k+margin n := by
  unfold wave
  rw [demand,pulse]
  push_cast
  simp only [pow_succ]
  field_simp
  ring

end AngleGrid

end Directions
