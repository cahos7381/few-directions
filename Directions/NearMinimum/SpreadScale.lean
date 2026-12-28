module

public import Directions.NearMinimum.SpreadEnergy
public import Directions.NearMinimum.SpreadPeel
public import Directions.Occupancy.TenthScale

/-!
# Calibrating the scales from the observer count and the number of triangles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

open Tenth

theorem roots (hr : 0 < r) : ∃ H, 0 < H ∧ H^2 ≤ r ∧ r ≤ 4*H^2 ∧ r ≤ (H+1)^2 ∧ (H+1)^2 ≤ 4*r := by
  have h : r < (Nat.sqrt r+1)^2 := Nat.lt_succ_sqrt' r
  have hl := Nat.sqrt_le' r
  have hp : 0<Nat.sqrt r := by by_contra! hn;rw [show Nat.sqrt r=0 by omega] at h;norm_num at h;omega
  have ht := Nat.pow_le_pow_left (show Nat.sqrt r+1 ≤ 2*Nat.sqrt r by omega) 2
  rw [mul_pow] at ht
  exact ⟨_,hp,hl,by omega,h.le,by omega⟩

/-- The three terms account for saturation, the diagonal, and the main
incidence bound. The second incidence term follows by interpolation. -/
theorem threshold (hr : 0 < r) (hn : 0 < n) (hc : 10 ≤ c) :
    ∃ J, c ≤ J ∧ c*n ≤ J*r ∧ c^9*n^5 ≤ J^9*r^2 ∧
      (J ≤ 2*c ∨ J*r ≤ 2*c*n ∨ J^9*r^2 ≤ (2*c)^9*n^5) := by
  have hx : ∃ J, c ≤ J ∧ c*n ≤ J*r ∧ c^9*n^5 ≤ J^9*r^2 := by
    refine ⟨c*n,Nat.le_mul_of_pos_right _ hn,Nat.le_mul_of_pos_right _ hr,?_⟩
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide : 5 ≤ 9))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hr _))
  let J := Nat.find hx
  obtain ⟨h₁,h₂,h₃⟩ := Nat.find_spec hx
  change c ≤ J at h₁
  refine ⟨J,h₁,h₂,h₃,?_⟩
  have hm := Nat.find_min hx (show J-1<J by omega)
  have he : J ≤ 2*(J-1) := by omega
  push Not at hm
  by_cases hl : c ≤ J-1
  · by_cases hd : c*n ≤ (J-1)*r
    · right;right
      calc
        _ ≤ (2*(J-1))^9*r^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 9)
        _ = 2^9*((J-1)^9*r^2) := by ring
        _ ≤ 2^9*(c^9*n^5) := Nat.mul_le_mul_left _ (hm hl hd).le
        _ = _ := by ring
    right;left
    have := Nat.mul_le_mul_right r he
    rw [mul_assoc] at this
    rw [mul_assoc 2 c]
    omega
  left;omega

theorem second_term (hr : 0<r) (hc : 10≤c) (hq : q ≤ 100*n)
    (hj : c*n ≤ J*r) (hm : c^9*n^5 ≤ J^9*r^2) :
    c^3*n^2*q ≤ J^5*r^2 := by
  apply monotone_pow (by decide : 2 ≠ 0)
  calc
    _ ≤ (c^3*n^2*(100*n))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hq) _
    _ = 10^4*(c^6*n^6) := by ring
    _ ≤ c^4*(c^6*n^6) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
    _ = (c^9*n^5)*(c*n) := by ring
    _ ≤ (J^9*r^2)*(J*r) := Nat.mul_le_mul hm hj
    _ ≤ (J^9*r^2)*(J*r)*r := Nat.le_mul_of_pos_right _ hr
    _ = _ := by ring

end Spread

end Views

end Directions
