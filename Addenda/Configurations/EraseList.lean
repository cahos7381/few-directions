module

public import Addenda.Configurations.EraseOdd

/-!
# Constant-size list of possible corrections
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
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def exceptional : List ℕ := [2,4,6,10,12,14,20,30,42,60]

def ready (h e : ℕ) : Bool := decide (e ∣ h ∧ ¬(2*e ∣ h))

def key (h e : ℕ) := if e = 2 then 0 else 1+residual h e

def candidates (h : ℕ) : List ℕ :=
  (if 3 ∣ h then [5,9] else [1]) ++ (exceptional.filter (ready h)).map (key h)

def number (h : ℕ) : ℕ :=
  if 3 ∣ h then
    if 8 ∣ h then 2
    else if 4 ∣ h then (if 45 ∣ h then 5 else 4)
    else if 5 ∣ h then (if 7 ∣ h then 6 else 5)
    else if (7 ∣ h ↔ 9 ∣ h) then 4 else 3
  else if 4 ∣ h then 1 else 2

theorem ready_iff (he : 0 < e) : ready h e = true ↔ Eligible h e := by
  rw [ready,decide_eq_true_eq,Eligible,and_iff_right he]
  apply and_congr_right
  intro hd
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd,Nat.dvd_div_iff_mul_dvd hd,mul_comm e]

theorem factors (he : e ∈ exceptional) : 0 < e ∧ e ∣ 2520 ∧ 2*e ∣ 2520 ∧ 3*e ∣ 2520 := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem small_orders (he : Even e) (ha : ¬active e) : e ∈ exceptional := by
  have hd : e ∣ 60 ∨ e ∣ 42 := by unfold active at ha;tauto
  have hx : ∀ i : Fin 61, Even (i:ℕ) → (i:ℕ) ∣ 60 ∨ (i:ℕ) ∣ 42 → (i:ℕ) ∈ exceptional :=
    by decide +kernel
  have hl : e < 61 := by
    rcases hd with hd|hd
    · have := Nat.le_of_dvd (by decide : 0 < 60) hd;omega
    have := Nat.le_of_dvd (by decide : 0 < 42) hd;omega
  exact hx ⟨e,hl⟩ he hd

example : (candidates 210).dedup.length = 6 := by decide +kernel

end Deletion
end Triple

end Trace

end Directions
