/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.LatticeTail

public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Residue characteristics and ordinary local absolute values
-/

@[expose] public section
noncomputable section
open Finset Filter WithZero NumberField
open scoped Classical

namespace Directions.LatticeGap

variable {I K : Type*} [Field K] [NumberField K] {P : ℕ → Finset I}
    {Q : I → K × K} {N : ℕ}

def residuePrime (v : Place K) : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)

theorem prime_residue (v : Place K) : (residuePrime v).Prime := by
  let := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _

theorem val_nat_lt_one (v : Place K) (n : ℕ) :
    v.valuation K (n : K) < 1 ↔ residuePrime v ∣ n := by
  have hv := v.valuation_lt_one_iff_mem (K:=K) (n : 𝓞 K)
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast] at hv
  unfold residuePrime
  rw [← CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) (ringChar _)]
  simpa only [map_natCast] using hv

theorem small_iff {v : Place K} :
    v ∈ small K N ↔ residuePrime v ≤ N := by
  rw [mem_small,val_nat_lt_one,(prime_residue v).dvd_factorial]

theorem outside_iff {x : K} :
    Outside N x ↔ ∀ v : Place K, N < residuePrime v → v.valuation K x ≤ 1 := by
  simp only [Outside,small_iff,not_le]

theorem Tight.comap {U W : Type*} [LinearOrder U] [LinearOrder W] {g : I → U} {f : U → W}
    (h : Tight P (fun i => f (g i))) (hf : StrictMono f) (hu : ∀ s, ∃ r, s ≤ f r) :
    Tight P g := by
  intro q
  obtain ⟨s,hs⟩ := h q
  obtain ⟨r,hr⟩ := hu s
  refine ⟨r,?_⟩
  filter_upwards [hs] with T ht
  apply le_trans _ ht
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,hh⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hr.trans_lt (hf hh)⟩

theorem finite_tight_of_abv
    (h : ∀ v : Place K, residuePrime v ≤ N → ∃ b : NNReal, ∃ hb : 1 < b,
      Tight P (fun i => max (v.adicAbv hb (Q i).1) (v.adicAbv hb (Q i).2))) :
    FiniteTight P Q N := by
  intro v hv
  obtain ⟨b,hb,ht⟩ := h v (small_iff.mp hv)
  let φ := WithZeroMulInt.toNNReal (ne_zero_of_lt hb)
  let f : WithZero (Multiplicative ℤ) → ℝ := fun r => φ r
  have hf : StrictMono f := fun _ _ he =>
    NNReal.coe_lt_coe.mpr (WithZeroMulInt.toNNReal_strictMono hb he)
  apply Tight.comap (f:=f) _ hf
  · intro s
    have hpos : 1 < f (exp (1:ℤ)) := by
      have h1 : f 1 = 1 := by simp [f,φ]
      exact h1.symm.trans_lt (hf (one_lt_exp_iff.mpr (by decide)))
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt s hpos
    refine ⟨exp (1:ℤ) ^ n,?_⟩
    simpa only [f,map_pow,NNReal.coe_pow] using hn.le
  simp only [hf.monotone.map_max]
  exact ht

end Directions.LatticeGap
