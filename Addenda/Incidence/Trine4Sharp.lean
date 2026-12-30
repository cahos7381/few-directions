module

public import Addenda.Incidence.Trine4Fibres
public import Addenda.Limits.Cubic

/-!
# Explicit cubic bounds with a smaller threshold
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
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ} {α β γ δ : ℂ}

open Quartic Spectrum Chord

theorem fixed (hk : 27500 ≤ k) (hm : m ≤ 3) (hn : 2 < offset k m) :
    (2*k+2)^3 ≤ 96*(fibre k m).ncard + 84*10^15*(2*k+2)^2 ∧
    (fibre k m).ncard ≤ 5*10^15*(2*k+2)^3 := by
  have hc : (2*k+2)^3 ≤ 48*k.choose 3 + 18*(2*k+2)^2 := by
    have he := Nat.pow_sub_le_descFactorial k 3
    rw [Nat.descFactorial_eq_factorial_mul_choose,show k+1-3=k-2 by omega] at he
    change (k-2)^3 ≤ 6*k.choose 3 at he
    have hh : (2*k+2)^3 ≤ 8*(k-2)^3+18*(2*k+2)^2 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
      rw [Nat.add_sub_cancel_left]
      nlinarith
    omega
  have hb : k.choose 3 ≤ k.choose m * k.choose (3-m) := by
    apply le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos hm))
    rw [Nat.choose_mul hm]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le ..))
  have hl : 2*(2*k).choose 2 ≤ (2*k+2)^2 := by
    have he := Nat.descFactorial_le_pow (2*k) 2
    rw [Nat.descFactorial_eq_factorial_mul_choose] at he
    exact he.trans (Nat.pow_le_pow_left (by omega) _)
  have hd : (2*k).gcd conductor ≤ conductor := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right ..)
  have hx := Nat.mul_le_mul_left ((2*k).choose 2)
    (show fee (2*k) ≤ 33^2*(16*conductor) from Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  have hu : Even (2*k+2) := (even_two_mul _).add (by decide)
  have hf := (Quartic.upper (by omega) hu).1
  have := Set.ncard_le_ncard (other hk hm hn) (hf.subset Set.sdiff_subset)
  have := lower hk hm (by omega)
  have := (Trine.precise (by omega) hu).2
  unfold conductor at hx
  omega

theorem order_three (hk : 15*10^17 ≤ k) (hm : m ≤ 3) (hn : 2 < offset k m) :
    (fibre k m).Finite ∧ (2*k+2)^3 ≤ 100*(fibre k m).ncard ∧
    (fibre k m).ncard ≤ 5*10^15*(2*k+2)^3 := by
  obtain ⟨hl,hu⟩ := fixed (by omega) hm hn
  have hh : 3*10^18*(2*k+2)^2 ≤ (2*k+2)^3 := by
    rw [pow_succ _ 2,mul_comm ((2*k+2)^2)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨finite (by omega) hm (by omega),by omega,hu⟩

end Four

end Trine

end Trace

end Directions
