module

public import Addenda.Limits.PackOrder

/-!
# All required factorizations of small orders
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

theorem spec_6 : Spec 6 2 := ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem spec_12 : Spec 12 2 := ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem spec_30 : Spec 30 5 := ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem spec_42 : Spec 42 7 := ⟨by decide,by decide,by decide,by decide +kernel⟩
theorem spec_60 : Spec 60 5 := ⟨by decide,by decide,by decide,by decide +kernel⟩

def bonus (h : ℕ) : ℤ :=
  if 8 ∣ h then 0
  else if 4 ∣ h then -36 + (if 5 ∣ h then 96 else 0)
  else -24 + (if 5 ∣ h then 192 else 0) + (if 7 ∣ h then 96 else 0)

theorem bonus_period (h : ℕ) : bonus (period h) = bonus h := by
  have hg (k : ℕ) (hk : k ∣ 420) : k ∣ h.gcd 420 ↔ k ∣ h :=
    ⟨fun e => e.trans (Nat.gcd_dvd_left ..),fun e => Nat.dvd_gcd e hk⟩
  have ht : ¬8 ∣ h.gcd 420 := fun e => (by decide : ¬8 ∣ 420) (e.trans (Nat.gcd_dvd_right ..))
  by_cases he : 8 ∣ h
  · simp [bonus,period,he]
  simp only [period,bonus,he,ht,ite_false,hg 4 (by decide),hg 5 (by decide),hg 7 (by decide)]


def Checked : Prop :=
  table 6 = 0 ∧ table 12 = 4 ∧ table 30 = 96 ∧ table 42 = 80 ∧
    table 60 = 100 ∧ table 84 = 100 ∧ table 210 = 368 ∧ table 420 = 580

theorem Checked.shift (hc : Checked) (hv : Even h) (ht : 3 ∣ h) :
    3*(table (period h) : ℤ) = 4*(period h : ℤ) + bonus h := by
  rw [←bonus_period h]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hc
  have h₀ : table 0 = 0 := rfl
  have hp := period_options hv ht
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with e|e|e|e|e|e|e|e|e <;> rw [e] <;>
    norm_num [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,bonus]

theorem Checked.correct (hc : Checked) (hh : 0 < h) (hv : Even h) :
    3*(correction h : ℤ) = if 3 ∣ h then 4*(h:ℤ) + bonus h else 0 := by
  rw [correction]
  split
  next ht =>
    have hx := hc.shift hv ht
    have hp := period_le hh
    have hd : 3 ∣ period h := by
      rw [period]
      split
      · exact dvd_zero _
      exact Nat.dvd_gcd ht (by decide)
    omega
  simp

end Packing
end Triple

end Trace

end Directions
