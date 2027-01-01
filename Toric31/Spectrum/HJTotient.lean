/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.HeightSigned

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Joint

open Label Fibres Levels RealModel GrowthTypes
open scoped Pointwise Topology

variable {d n m h D r s f N : ℕ} {B : Finset (Grid d)}
variable {T : Finset Point} {p z w : Point} {q : Fin d → ℂ} {L U : Finset ℂ}

theorem totient_square (n : ℕ) :
    n≤2*n.totient^2 ∧ (Odd n → n≤n.totient^2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n=0
    · subst n
      simp
    by_cases h₁ : n=1
    · subst n
      simp
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h₁
    have hm : 0<m := Nat.pos_of_ne_zero (right_ne_zero_of_mul h₀)
    have hp' := hp.two_le
    obtain ⟨h,h'⟩ := ih m (by nlinarith)
    by_cases h₂ : p=2
    · subst p
      refine ⟨?_,by simp⟩
      rcases Nat.even_or_odd m with he|ho
      · rw [Nat.totient_two_mul_of_even he]
        nlinarith
      rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.mul_le_mul_left _ (h' ho)
    have hl : p≤p.totient^2 := by
      rw [Nat.totient_prime hp]
      have hu : 3≤p := by omega
      have hu' : p-1+1=p := by omega
      nlinarith
    have hs := Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) 2
    rw [mul_pow] at hs
    refine ⟨?_,fun ho => (Nat.mul_le_mul hl (h' (Nat.odd_mul.mp ho).2)).trans hs⟩
    calc
      p*m ≤ p.totient^2 * (2*m.totient^2) := Nat.mul_le_mul hl h
      _ = 2*(p.totient^2 * m.totient^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs

theorem phase_bound (hf : 0<f) (hN : 0<N) (hD : D=f.totient*N) :
    f≤2*D^2 ∧ N≤D := by
  subst D
  exact ⟨(totient_square f).1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hN) _)),
    Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hf)⟩

end Toric.Joint

end ComplexGap


end Directions.Critical
