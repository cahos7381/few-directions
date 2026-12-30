/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.Extension

/-!
# Simultaneous powering of roots of unity
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

theorem power_galois {h e : ℕ} (hh : 0 < h) (he : e.Coprime h) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x ∈ roots h, σ x = x^e := by
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hw : IsAlgebraic ℚ (Apex.edge h) :=
    IsAlgebraic.of_pow hh (by rw [hg.pow_eq_one]; exact isAlgebraic_one)
  have hm : minpoly ℚ (Apex.edge h) = minpoly ℚ (Apex.edge h ^ e) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hg hh).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh)
  obtain ⟨σ,hσ⟩ := Extension.extend hw hm
  refine ⟨σ,?_⟩
  intro x hx
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  rw [map_pow,hσ,← pow_mul,mul_comm e, pow_mul]

variable {m : ℕ}

theorem twice_coprime (hm : Odd m) : (m+2).Coprime (2*m) := by
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_add_self_left, Nat.coprime_two_right]
    exact hm
  rw [Nat.coprime_self_add_left, Nat.coprime_two_left]
  exact hm

end Cotangent
