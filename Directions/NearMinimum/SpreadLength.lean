module

public import Directions.NearMinimum.SpreadWindow

/-!
# Choosing an integer block length and the crossing-number threshold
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
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}

def Long (r n m h : ℕ) := (2*10^15)^9*m^27*h^18 < n^13*r^20

theorem long_scale (hn : 10^10 ≤ n) (hr : r ≤ n) (hm : n ≤ m)
    (hh : 0<h) (hl : Long r n m h) :
    16 ≤ r ∧ 8*h ≤ r ∧ n^4 ≤ r^7 ∧ r^2 ≤ n^5 := by
  have hp : 0<n := by omega
  have h₁ : n^14*(16*h)^18 < r^20 := by
    apply lt_of_mul_lt_mul_left' (a:=n^13)
    apply lt_of_le_of_lt _ hl
    calc
      _ = 16^18*n^27*h^18 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hm _))
  have h₂ : 16*h ≤ r := by
    by_contra! h
    have ht : r^2 ≤ n^14 := (Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right hp (by decide))
    exact h₁.not_ge (by rw [show r^20=r^2*r^18 by ring];exact Nat.mul_le_mul ht (Nat.pow_le_pow_left h.le _))
  refine ⟨by omega,by omega,?_,(Nat.pow_le_pow_left hr _).trans
    (Nat.pow_le_pow_right hp (by decide))⟩
  apply Tenth.monotone_pow (by decide : 3 ≠ 0)
  have ha : n^14 ≤ r^20 := (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<16*h) 18)).trans h₁.le
  rw [←pow_mul,←pow_mul]
  exact (Nat.pow_le_pow_right hp (by decide : 4*3 ≤ 14)).trans
    (ha.trans (Nat.pow_le_pow_right (by omega) (by decide : 20 ≤ 7*3)))

theorem block_length (hr : 0<r) (hm : r ≤ m) (hh : 0<h) :
    ∃ L, 0<L ∧ L*r ≤ 8*m*h ∧ 4*(m/L)*h ≤ r := by
  let L := 8*m*h/r
  have ht : r ≤ 8*m*h := (show r ≤ 8*m by omega).trans (Nat.le_mul_of_pos_right _ hh)
  have hp : 0<L := Nat.div_pos ht hr
  refine ⟨L,hp,Nat.div_mul_le_self _ _,?_⟩
  have hx : 8*m*h < (L+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self L)
  have ha : L+1 ≤ 2*L := by omega
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [Nat.mul_le_mul_right h (Nat.div_mul_le_self m L),hx,Nat.mul_le_mul_right r ha]

theorem Long.contradiction (h₁ : Long r n m h) (h₂ : L*r ≤ 8*m*h)
    (h₃ : K ≤ m*L^2) (h₄ : n^13*r^2 ≤ (16*10^12*K)^9) : False := by
  apply h₁.not_ge
  calc
    _ = n^13*r^2*r^18 := by ring
    _ ≤ (16*10^12*K)^9*r^18 := Nat.mul_le_mul_right _ h₄
    _ ≤ (16*10^12*(m*L^2))^9*r^18 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h₃) _)
    _ = (16*10^12*m)^9*(L*r)^18 := by ring
    _ ≤ (16*10^12*m)^9*(8*m*h)^18 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ _)
    _ = (16*10^12*8^2)^9*m^27*h^18 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Spread

end Views

end Directions
