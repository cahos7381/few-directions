module

public import Directions.Margin.TorsionTransport
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# A common step for a short progression of cyclotomic automorphisms
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Conductor

open Directions.Torsion

variable {x y u v w z p q : ℂ} {n h d e k : ℕ}

/-- Prime by prime, force the step h*c to be zero or one. In either
case c itself is a unit. -/
theorem step (hn : 0 < n) (hh : ∀ r : ℕ, r.Prime → r ≤ k → r ∣ h) :
    ∃ c : ℕ, c.Coprime n ∧ ∀ t : ℕ, t < k → (h*c*t+1).Coprime n := by
  have local_step (r : ℕ) (hr : r.Prime) :
      ∃ c : ℕ, ¬ r ∣ c ∧ ∀ t : ℕ, t < k → ¬r ∣ h*c*t+1 := by
    by_cases hd : r ∣ h
    · refine ⟨1,hr.not_dvd_one,fun t _ he => hr.not_dvd_one ?_⟩
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd 1) t)).mp he
    obtain ⟨c,_,hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hr.coprime_iff_not_dvd.mpr hd).symm hr.one_lt
    have he : h*c ≡ 1 [MOD r] := hc.trans (Nat.mod_eq_of_lt hr.one_lt).symm
    refine ⟨c,fun ha => hr.not_dvd_one ((he.dvd_iff (dvd_refl r)).mp (dvd_mul_of_dvd_right ha h)),?_⟩
    intro t ht hv
    have hlt : k < r := lt_of_not_ge (fun hrk => hd (hh r hr hrk))
    have hv' := (((he.mul_right t).add_right 1).dvd_iff (dvd_refl r)).mp hv
    rw [one_mul] at hv'
    exact not_lt_of_ge (Nat.le_of_dvd (by omega) hv') (by omega)
  choose! a ha using local_step
  obtain ⟨c,hc⟩ := Nat.chineseRemainderOfFinset a id n.primeFactors
    (fun _ hr => (Nat.mem_primeFactors.mp hr).1.ne_zero)
    (fun _ hr _ hs hn => (Nat.coprime_primes (Nat.mem_primeFactors.mp hr).1
      (Nat.mem_primeFactors.mp hs).1).mpr hn)
  refine ⟨c,Nat.Coprime.symm (Nat.coprime_of_dvd ?_),fun t ht =>
    Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  · intro r hr hd
    have he : c ≡ a r [MOD r] := hc r (Nat.mem_primeFactors.mpr ⟨hr,hd,hn.ne'⟩)
    exact mt (he.dvd_iff (dvd_refl r)).mp (ha r hr).1
  intro r hr hd
  have he : c ≡ a r [MOD r] := hc r (Nat.mem_primeFactors.mpr ⟨hr,hd,hn.ne'⟩)
  exact mt ((((he.mul_left h).mul_right t).add_right 1).dvd_iff (dvd_refl r)).mp
    ((ha r hr).2 t ht)

theorem lower (hx : x^n = 1) (he : e.Coprime n) (ht : x^(h*e) = 1) : x^h = 1 := by
  have hc := he.symm.of_dvd_left (orderOf_dvd_of_pow_eq_one hx)
  exact orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one ht))

end Conductor

end Directions
