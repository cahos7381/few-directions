module

public import Addenda.Incidence.TrineCubic

/-!
# The cubic error term is sharp in order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}

open Quartic Spectrum Chord

theorem compare (hn : 55002 ≤ n) (hv : Even n) :
    (n-2).choose 3 ≤ 4*(others n).ncard + 2*((n-2).choose 2*fee (n-2)) := by
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  simpa [Nat.sub_add_cancel (by omega : 2 ≤ n)] using cubic (by omega) he

theorem precise (hn : 55002 ≤ n) (hv : Even n) :
    n^3 ≤ 24*(others n).ncard + 21*10^15*n^2 ∧
    24*(others n).ncard ≤ 12*10^16*n^3 := by
  have hc : n^3 ≤ 6*(n-2).choose 3 + 12*n^2 := by
    have he := Nat.pow_sub_le_descFactorial (n-2) 3
    rw [Nat.descFactorial_eq_factorial_mul_choose,show (n-2)+1-3=n-4 by omega] at he
    change (n-4)^3 ≤ 6*(n-2).choose 3 at he
    apply le_trans _ (Nat.add_le_add_right he _)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ n)
    rw [Nat.add_sub_cancel_left]
    nlinarith
  have hl : 2*(n-2).choose 2 ≤ n^2 := by
    have he := Nat.descFactorial_le_pow (n-2) 2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at he
    exact he.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hb : 6*(n-2).choose 3 ≤ n^3 := by
    have he := Nat.descFactorial_le_pow (n-2) 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at he
    exact he.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hd : (n-2).gcd conductor ≤ conductor := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
  have hx := Nat.mul_le_mul_left ((n-2).choose 2)
    (show fee (n-2) ≤ 33^2*(16*conductor) from Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  have hy := Nat.mul_le_mul_left ((n-2).choose 3)
    (show cost (n-2) ≤ 33^3*(16*conductor) from Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  have hz := Nat.pow_le_pow_left (show n+18 ≤ 2*n by omega) 3
  rw [mul_pow] at hz
  have := compare hn hv
  have := Quartic.rare (by omega) hv
  unfold conductor at hx hy
  omega

theorem sharp (hn : 10^18 ≤ n) (hv : Even n) :
    n^3 ≤ 25*(others n).ncard ∧ (others n).ncard ≤ 5*10^15*n^3 := by
  obtain ⟨hl,hu⟩ := precise (by omega) hv
  have hs : (10^18)*n^2 ≤ n^3 := by
    rw [pow_succ n 2,mul_comm (n^2) n]
    exact Nat.mul_le_mul_right _ (by omega)
  omega



end Trine

end Trace

end Directions
