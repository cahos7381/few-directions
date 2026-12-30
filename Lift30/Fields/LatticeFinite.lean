/-
Few Directions Project. Apache-2.0.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-!
# One denominator at all finite places

The finite places below the cutoff N are exactly those where N! has valuation
less than one. If all other valuations are at most one and those finitely
many are bounded by exp m, then (N!)^m clears the denominator everywhere.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain WithZero
open scoped Classical

namespace Directions.LatticeGap

variable (K : Type*) [Field K] [NumberField K]

abbrev Place := HeightOneSpectrum (𝓞 K)

theorem finite_small (N : ℕ) :
    {v : Place K | v.valuation K (N.factorial : K) < 1}.Finite := by
  let I : Ideal (𝓞 K) := Ideal.span {(N.factorial : 𝓞 K)}
  have hI : I ≠ 0 := by
    simpa only [I,Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot,Nat.cast_eq_zero]
      using (Nat.factorial_pos N).ne'
  let := UniqueFactorizationMonoid.fintypeSubtypeDvd I hI
  have hf : {J : Ideal (𝓞 K) | J ∣ I}.Finite := Set.finite_coe_iff.mp inferInstance
  refine (hf.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
  intro v hv
  apply (v.valuation_lt_one_iff_dvd (K:=K) (N.factorial : 𝓞 K)).mp
  change v.valuation K (algebraMap (𝓞 K) K N.factorial) < 1
  rw [map_natCast]
  exact hv

def small (N : ℕ) : Finset (Place K) := (finite_small K N).toFinset

variable {K}

@[simp] theorem mem_small {v : Place K} {N : ℕ} :
    v ∈ small K N ↔ v.valuation K (N.factorial : K) < 1 :=
  Set.Finite.mem_toFinset _

theorem val_nat (v : Place K) (n : ℕ) : v.valuation K (n : K) ≤ 1 := by
  simpa only [map_natCast] using v.valuation_le_one (K:=K) (n : 𝓞 K)

theorem val_small {N : ℕ} {v : Place K} (hv : v ∈ small K N) :
    v.valuation K (N.factorial : K) ≤ exp (-1:ℤ) := by
  have hh := mem_small.mp hv
  have hn := (Valuation.ne_zero_iff (v.valuation K)).2
    (Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne')
  rw [← exp_log hn,exp_lt_one_iff] at hh
  rw [← exp_log hn,exp_le_exp]
  omega

def Outside (N : ℕ) (x : K) : Prop :=
  ∀ v : Place K, v ∉ small K N → v.valuation K x ≤ 1

theorem clear_of_bounded {N m : ℕ} {x : K} (hout : Outside N x)
    (hin : ∀ v ∈ small K N, v.valuation K x ≤ exp (m:ℤ)) :
    IsIntegral ℤ (((N.factorial^m : ℕ) : K)*x) := by
  suffices ∀ v : Place K, v.valuation K (((N.factorial^m : ℕ) : K)*x) ≤ 1 by
    obtain ⟨y,hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ this
    rw [← hy]
    exact y.isIntegral_coe
  intro v
  rw [map_mul]
  by_cases hv : v ∈ small K N
  · rw [Nat.cast_pow,map_pow]
    apply (mul_le_mul (pow_le_pow_left₀ zero_le (val_small hv) m)
      (hin v hv) zero_le zero_le).trans
    rw [← exp_nsmul, ← exp_add,exp_le_one_iff]
    simp
  exact (mul_le_mul (val_nat v _) (hout v hv) zero_le zero_le).trans_eq (one_mul _)

end Directions.LatticeGap
