module

public import Addenda.Limits.PackPeriod
public import Addenda.Limits.PackClosed

/-!
# A period of the count is a period of both lower coefficients
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Packing

variable {h i j k l n m a b c d t : ℕ} {z x y p : ℂ}
variable {L R W : List ℕ} {A X : Finset ℂ}

def slope (h : ℕ) : ℤ :=
  (if 4 ∣ h then -9 else -15) + (if 3 ∣ h then 16 else 0)

def intercept (h : ℕ) : ℤ :=
  (if 4 ∣ h then 0 else 18) + (if 3 ∣ h then 4*bonus h else 0)

theorem expand (h : ℕ) :
    twelve h = 3*(h:ℤ)^2 + slope h * (h:ℤ) + intercept h := by
  unfold twelve slope intercept
  split_ifs <;> ring

theorem shift_slope : cyclic slope := by
  intro h
  simp only [slope,←Nat.dvd_add_iff_left (by decide : 3 ∣ 840),
    ←Nat.dvd_add_iff_left (by decide : 4 ∣ 840)]

theorem shift_intercept : cyclic intercept := by
  intro h
  have h₁ : bonus (h+840) = bonus h := by rw [←bonus_period (h+840),cycle,bonus_period]
  simp only [intercept,h₁,←Nat.dvd_add_iff_left (by decide : 3 ∣ 840),
    ←Nat.dvd_add_iff_left (by decide : 4 ∣ 840)]

theorem shifts (h : ℕ) : twelve (h+840) =
    twelve h + 840 * (6*(h:ℤ) + 2520 + slope h) := by
  rw [expand,expand,shift_slope _,shift_intercept _]
  push_cast
  ring

theorem inherit (ht : flat n d twelve) : flat n d slope := by
  intro x hx he
  have h₁ := ht x hx he
  have h₂ := ht (x+840) (by omega) (he.add (by decide))
  rw [delta3] at h₁ ⊢
  rw [delta3,add_right_comm x 840,add_right_comm x 840,add_right_comm x 840,shifts,shifts,
      shifts,shifts] at h₂
  push_cast at h₂
  linarith

theorem intercept_eq (hd : Even d) (ht : flat n d twelve) (hn : n ≤ h) (he : Even h) :
    intercept (h+d) = intercept h := by
  have ha {x : ℕ} (hx : n ≤ x) (he : Even x) := shift_slope.constant hd (inherit ht) hx he
  apply shift_intercept.constant hd _ hn he
  intro x hx hv
  have hi := ht x hx hv
  rw [delta3] at hi ⊢
  simp only [expand] at hi
  have h₁ : slope (x+2*d) = slope x := by
    rw [show x+2*d = x+d+d by omega,ha (by omega) (hv.add hd),ha hx hv]
  have h₂ : slope (x+3*d) = slope x := by
    rw [show x+3*d = x+2*d+d by omega,ha (by omega) (hv.add (hd.mul_left 2)),h₁]
  rw [h₁,h₂,ha hx hv] at hi
  push_cast at hi
  linear_combination hi

end Packing
end Triple

end Trace

end Directions
