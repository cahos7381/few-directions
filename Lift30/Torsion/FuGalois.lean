/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Ten28Extension
public import Lift30.Torsion.FuSigns

/-!
# Simultaneous powering of the relevant roots of unity
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu


theorem power_galois {h e : ℕ} (hh : 0 < h) (he : e.Coprime h) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x ∈ roots h, σ x = x^e := by
  let : NeZero h := ⟨hh.ne'⟩
  have hg := Apex.edge_root hh
  have hw : IsAlgebraic ℚ (Apex.edge h) :=
    IsAlgebraic.of_pow hh (by rw [hg.pow_eq_one]; exact isAlgebraic_one)
  have hm : minpoly ℚ (Apex.edge h) = minpoly ℚ (Apex.edge h ^ e) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hg hh).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hg.pow_of_coprime e he) hh)
  obtain ⟨σ,hσ⟩ := Ten28.extend hw hm
  refine ⟨σ,?_⟩
  intro x hx
  obtain ⟨k,_,rfl⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hh).mp hx)
  rw [map_pow,hσ,← pow_mul,mul_comm e, pow_mul]

theorem exists_galois {m : ℕ} (hm : Odd m) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x ∈ roots (4*m), σ x = x^(m+2) := by
  apply power_galois (by obtain ⟨k,hk⟩ := hm; omega)
  rw [show 4*m = 2*(2*m) by omega]
  exact Nat.Coprime.mul_right (by rw [Nat.coprime_add_self_left, Nat.coprime_two_right]; exact hm)
    (twice_coprime hm)

end Directions.BandGap.Lift.Fu
