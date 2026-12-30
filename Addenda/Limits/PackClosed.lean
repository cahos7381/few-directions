module

public import Addenda.Limits.PackBasis

/-!
# A divisibility formula for the complete-polygon count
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

def twelve (h : ℕ) : ℤ :=
  3*(h:ℤ)^2 - (if 4 ∣ h then 9*(h:ℤ) else 15*(h:ℤ)-18) +
    (if 3 ∣ h then 16*(h:ℤ) + 4*bonus h else 0)

theorem base (hv : Even h) :
    12*(value h : ℤ) =
      3*(h:ℤ)^2 - (if 4 ∣ h then 9*(h:ℤ) else 15*(h:ℤ)-18) + 12*(correction h : ℤ) := by
  have a : (value h : ℤ) + ↑(h/4) =
      ↑((h/2).choose 2) + ↑((2*(h/4)).choose 2) + (correction h : ℤ) := by
    exact_mod_cast value_add h
  have b (n : ℕ) : 2*(n.choose 2 : ℤ) + n = (n:ℤ)^2 := by exact_mod_cast Numeric.choose n
  have c := b (h/2)
  have d := b (2*(h/4))
  have e : (h:ℤ) = 2*↑(h/2) := by exact_mod_cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp hv)).symm
  rw [Nat.even_iff] at hv
  split
  · have e₁ : (h:ℤ) = 4*↑(h/4) := by omega
    have e₂ : (↑(2*(h/4)):ℤ) = ↑(h/2) := by omega
    rw [e₂] at d
    rw [e]
    linarith
  have e₁ : (h:ℤ) = 4*↑(h/4)+2 := by omega
  have e₂ : (↑(2*(h/4)):ℤ) = ↑(h/2)-1 := by omega
  rw [e₂] at d
  rw [e]
  linarith

theorem Checked.closed (hc : Checked) (hh : 0 < h) (hv : Even h) :
    12*(value h : ℤ) = twelve h := by
  have ht := hc.correct hh hv
  rw [base hv,twelve]
  split
  all_goals split at ht <;> split <;> omega

end Packing
end Triple

end Trace

end Directions
