/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.ComplexPacking.CGPair
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap.Dob

open Polynomial IntermediateField
open scoped ComplexConjugate
variable {ι : Type*} {q x y z : ℂ} {n m i j : ℕ}

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
variable {α β : L} {p k T : ℕ}

/-- An exponent is admissible when the powered generator still generates
the full field. -/
def Good (α : L) (m : ℕ) := ℚ⟮α^m⟯ = (⊤ : IntermediateField ℚ L)

theorem good_generator (q : ℂ) (hi : IsIntegral ℤ q) :
    Good (AdjoinSimple.gen ℚ q) 1 := by
  let := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  unfold Good
  rw [pow_one]
  apply eq_of_le_of_finrank_eq le_top
  rw [finrank_top',adjoin.finrank (IsIntegral.of_finite _ _),adjoin.finrank (hi.tower_top (A:=ℚ)),
    ←minpoly.algebraMap_eq (algebraMap ℚ⟮q⟯ ℂ).injective (AdjoinSimple.gen ℚ q),
    AdjoinSimple.algebraMap_gen]

def Good.basis (h : Good α m) : PowerBasis ℚ L :=
  let hi := IsIntegral.of_finite ℚ (α^m)
  PowerBasis.ofAdjoinEqTop' hi (Algebra.adjoin_eq_top_of_primitive_element hi.isAlgebraic h)

theorem Good.gen (h : Good α m) : h.basis.gen = α^m :=
  PowerBasis.ofAdjoinEqTop'_gen _ _

omit [FiniteDimensional ℚ L] in
private theorem pow_bezout {K : IntermediateField ℚ L} (hα : α ≠ 0)
    (hm : α^m ∈ K) (hn : α^n ∈ K) (hc : Nat.Coprime m n) : α∈K := by
  have zmem {u : L} (h : u ∈ K) (j : ℤ) : u^j ∈ K := by
    have e : algebraMap K L ((⟨u,h⟩:K)^j) = u^j := map_zpow₀ (algebraMap K L) _ _
    rw [←e]
    exact ((⟨u,h⟩:K)^j).property
  have he : (1:ℤ)=m*m.gcdA n+n*m.gcdB n := by
    rw [←Nat.gcd_eq_gcd_ab,hc.gcd_eq_one]
    rfl
  have h : α^((1:ℤ)) ∈ K := by
    rw [he,zpow_add₀ hα,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    exact mul_mem (zmem hm _) (zmem hn _)
  rwa [zpow_one] at h

private theorem halves {a b : ℕ} (hb : 0<b) (hle : a∣b) (hne : a≠b) :
    2*a ≤ b := by
  obtain ⟨k,rfl⟩ := hle
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [mul_comm]
  exact Nat.mul_le_mul_left a h

private theorem drop_degree (hα : α ≠ 0) (hg : Good α 1) (hp : ¬ Good α p)
    (hc : Nat.Coprime p n) :
    2 * Module.finrank ℚ ℚ⟮α^(p*n)⟯ ≤ Module.finrank ℚ ℚ⟮α^n⟯ := by
  have hle : ℚ⟮α^(p*n)⟯ ≤ ℚ⟮α^n⟯ :=
    adjoin_simple_le_iff.mpr (by
      rw [mul_comm,pow_mul]
      exact pow_mem (mem_adjoin_simple_self ..) _)
  have hle' : ℚ⟮α^(p*n)⟯ ≤ ℚ⟮α^p⟯ :=
    adjoin_simple_le_iff.mpr (by rw [pow_mul];exact pow_mem (mem_adjoin_simple_self ..) _)
  apply halves Module.finrank_pos (finrank_dvd_of_le_right hle)
  intro he
  rw [eq_of_le_of_finrank_eq hle he] at hle'
  apply hp
  unfold Good at *
  apply top_unique
  rw [←hg,pow_one]
  exact adjoin_simple_le_iff.mpr
    (pow_bezout hα (mem_adjoin_simple_self ..) (adjoin_simple_le_iff.mp hle') hc)


/-- Each distinct exceptional prime costs a factor of at least two in
field degree, even after all the other powers have been taken. -/
theorem bad_pow (hα : α ≠ 0) (hg : Good α 1) (S : Finset ℕ)
    (hS : ∀ p∈S, Nat.Prime p ∧ ¬ Good α p) :
    2^S.card * Module.finrank ℚ ℚ⟮α^(∏ p∈S,p)⟯ ≤ Module.finrank ℚ L := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero,one_mul,prod_empty]
    unfold Good at hg
    rw [hg,finrank_top']
  | @insert p S hp ih =>
    obtain ⟨hpp,hn⟩ := hS p (mem_insert_self ..)
    have hu (i : ℕ) (hi : i∈S) := hS i (mem_insert_of_mem hi)
    have hc : Nat.Coprime p (∏ i∈S,i) := Nat.Coprime.prod_right fun i hi =>
      (Nat.coprime_primes hpp (hu i hi).1).mpr (fun he => hp (he.symm ▸ hi))
    rw [card_insert_of_notMem hp,pow_succ,prod_insert hp,mul_assoc]
    exact (Nat.mul_le_mul_left _ (drop_degree hα hg hn hc)).trans (ih hu)

theorem bad_card (hα : α ≠ 0) (hg : Good α 1) (S : Finset ℕ)
    (hS : ∀ p∈S, Nat.Prime p ∧ ¬ Good α p) :
    (S.card:ℝ) ≤ Real.log (Module.finrank ℚ L : ℝ)/Real.log 2 := by
  have hh : 2^S.card ≤ Module.finrank ℚ L :=
    (Nat.le_mul_of_pos_right _ Module.finrank_pos).trans (bad_pow hα hg S hS)
  have hu := Real.log_le_log (by positivity : 0 < (2:ℝ)^S.card)
    (by exact_mod_cast hh : (2:ℝ)^S.card ≤ Module.finrank ℚ L)
  rw [Real.log_pow] at hu
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hu

end ComplexGap.Dob


end Directions.Critical
