module

public import Addenda.Angles.AngleGridClosure

/-!
# The obstructing configuration already lives on the predicted mesh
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

theorem jump_square (n : ℕ) : jump n ^ 2=1 := by
  rw [jump,←pow_mul,Nat.mul_comm,pow_mul];norm_num

theorem demand_jump (n : ℕ) : 1+9*jump n*(demand n:ℤ)=(3*(n:ℤ)+1)*jump n*2^n := by
  have h : 9*(demand n:ℤ)=(3*(n:ℤ)+1)*2^n-jump n := demand_closed n
  linear_combination jump n*h - jump_square n

theorem wave_multiple (hk : k≤n) :
    (2:ℤ)^k ∣ (demand k:ℤ)+3*jump n*(pulse k:ℤ)*(demand n:ℤ) := by
  have hp : IsCoprime (2:ℤ) 9 := ⟨-4,1,by norm_num⟩
  apply hp.pow_left.dvd_of_dvd_mul_left
  refine ⟨3*(k:ℤ)+1+9*jump n*(demand n:ℤ)-
    ((3*(n:ℤ)+1)*jump n*2^(n-k))*(-1:ℤ)^k,?_⟩
  have he : (2:ℤ)^n=2^k*2^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
  have hj := demand_jump n
  rw [he] at hj
  linear_combination demand_closed k + 9*jump n*(demand n:ℤ)*pulse_closed k - (-1:ℤ)^k*hj

theorem wave_integral (hn : 0<n) (hk : k≤n) :
    ∃ z : ℤ,wave n k=(z:ℝ)/demand n := by
  obtain ⟨z,hz⟩ := wave_multiple hk
  refine ⟨z,?_⟩
  have hd : (demand n:ℝ)≠0 := by exact_mod_cast (demand_pos hn).ne'
  have he : (demand k:ℝ)+3*(jump n:ℝ)*(pulse k:ℝ)*(demand n:ℝ)=2^k*(z:ℝ) := by
    exact_mod_cast hz
  unfold wave margin
  field_simp
  linarith

theorem hard_grid (hn : 0<n) : ∃ z : Fin n → ℤ,hard n=fractions (demand n) z := by
  have hd : (demand n:ℝ)≠0 := by exact_mod_cast (demand_pos hn).ne'
  have h : ∀ i : Fin n,∃ z : ℤ,hard n i=(z:ℝ)/demand n := by
    intro i
    obtain ⟨z,hz⟩ := wave_integral hn i.isLt.le
    refine ⟨z-⌊wave n i.val⌋*demand n,?_⟩
    rw [hard,Int.fract]
    push_cast
    rw [eq_div_iff hd,sub_mul]
    rw [eq_div_iff hd] at hz
    rw [hz]
  choose z hz using h
  exact ⟨z,funext hz⟩

end AngleGrid

end Directions
