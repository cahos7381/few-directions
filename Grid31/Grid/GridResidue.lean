/-
Few Directions Project. Apache-2.0.
-/
module

public import Grid31.Grid.GridCompress

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Grid

/-! A reduced polynomial has one class for each subset of the primes
of its modulus. This works simultaneously at 2 and at odd primes. -/

variable {M p k : ℕ} {A B s t : ℤ}

def code (M : ℕ) (s : ℤ) : Finset ℕ :=
  M.primeFactors.filter (fun p : ℕ => (p:ℤ) ∣ s)

theorem code_mem (M : ℕ) (s : ℤ) : code M s ∈ M.primeFactors.powerset :=
  mem_powerset.mpr (filter_subset ..)

theorem Reduced.prime_cancellation (h : Reduced M A B) (hp : p.Prime) (hk : p^k ∣ M)
    (hd : p ∣ M) (hs : Root M A B s) (ht : Root M A B t)
    (he : (p:ℤ) ∣ s ↔ (p:ℤ) ∣ t) : (p:ℤ)^k ∣ s-t := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have hk' : (p:ℤ)^k ∣ (M:ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr hk
  by_cases hs' : (p:ℤ) ∣ s
  · have ht' := he.mp hs'
    by_cases hk2 : 2 ≤ k
    · have hb := h.free p hp ((pow_dvd_pow p hk2).trans hk)
      have once (x : ℤ) (hx : (p:ℤ) ∣ x) (hr : Root M A B x) : (p:ℤ)^k ∣ x := by
        have hn : ¬ (p:ℤ) ∣ A*x+B := fun hf =>
          hb ((dvd_add_right (dvd_mul_of_dvd_right hx A)).mp hf)
        exact pp.pow_dvd_of_dvd_mul_right k hn (hk'.trans hr)
      exact dvd_sub (once s hs' hs) (once t ht' ht)
    have hh : k = 0 ∨ k = 1 := by omega
    rcases hh with rfl|rfl
    · simp
    · simpa using dvd_sub hs' ht'
  · have ht' := mt he.mpr hs'
    have hs'' := pp.pow_dvd_of_dvd_mul_left k hs' (hk'.trans hs)
    have ht'' := pp.pow_dvd_of_dvd_mul_left k ht' (hk'.trans ht)
    have ha : ¬ (p:ℤ) ∣ A := by
      intro ha
      have hb := pp.pow_dvd_of_dvd_mul_left 1 hs'
        (show (p:ℤ)^1 ∣ s*(A*s+B) by
          rw [pow_one]
          exact (Int.natCast_dvd_natCast.mpr hd).trans hs)
      rw [pow_one] at hb
      exact h.reg p hp hd ha ((dvd_add_right (dvd_mul_of_dvd_left ha s)).mp hb)
    exact pp.pow_dvd_of_dvd_mul_left k ha (by
      rw [show A*(s-t) = A*s+B-(A*t+B) by ring]
      exact dvd_sub hs'' ht'')

/-- Equal codes force spacing by the full reduced modulus. -/
theorem Reduced.spacing (h : Reduced M A B)
    (hs : Root M A B s) (ht : Root M A B t) (he : code M s = code M t) :
    (M:ℤ) ∣ s-t := by
  rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hd := (dvd_pow_self p hk0).trans hk
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hd,h.pos.ne'⟩
  have hv : p ∈ code M s ↔ p ∈ code M t := by rw [he]
  simp only [code,mem_filter,hp',true_and] at hv
  rw [← Int.natCast_dvd,Nat.cast_pow]
  exact h.prime_cancellation hp hk hd hs ht hv

end Directions.Grid
