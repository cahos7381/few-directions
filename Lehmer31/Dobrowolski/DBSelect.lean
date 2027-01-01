/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Dobrowolski.DBDegree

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

/-- Select exactly `k²` distinct admissible prime exponents in `[k,T]`. -/
theorem select (hα : α ≠ 0) (hg : Good α 1)
    (hT : (k:ℝ)^2 + k + Real.log (Module.finrank ℚ L : ℝ)/Real.log 2 ≤ Nat.primeCounting T) :
    ∃ S : Finset ℕ, S.card=k^2 ∧
      ∀ p∈S, Nat.Prime p ∧ Good α p ∧ k≤p ∧ p≤T := by
  let B := T.primesLE.filter (fun p => ¬Good α p)
  have hb := bad_card hα hg B (fun p hp =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have hj : k^2+k+B.card ≤ T.primesLE.card := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (add_le_add_right hb ((k:ℝ)^2+k)).trans hT
  have hc : k^2 ≤ (T.primesLE \ (B ∪ range k)).card := by
    have hu := card_union_le B (range k)
    rw [card_range] at hu
    have hv := card_le_card_sdiff_add_card (s:=T.primesLE) (t:=B ∪ range k)
    omega
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hc
  refine ⟨S,hs,fun p hp => ?_⟩
  obtain ⟨ht,hd⟩ := mem_sdiff.mp (hS hp)
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp ht
  exact ⟨hr,by_contra fun he => hd (mem_union_left _ (mem_filter.mpr ⟨ht,he⟩)),
    le_of_not_gt fun he => hd (mem_union_right _ (mem_range.mpr he)),hl⟩

omit [Algebra ℚ L] [FiniteDimensional ℚ L] in
theorem unique_powers (hα : α ≠ 0) (hnt : ∀ n : ℕ, 0<n → α^n ≠ 1) :
    Function.Injective (fun n : ℕ => α^n) := by
  have h {i j : ℕ} (hij : α^i=α^j) (hi : i<j) : False := by
    apply hnt (j-i) (by omega)
    rw [pow_sub₀ _ hα hi.le,←hij,mul_inv_cancel₀ (pow_ne_zero _ hα)]
  intro i j he
  rcases lt_trichotomy i j with hh|hh|hh
  · exact (h he hh).elim
  · exact hh
  exact (h he.symm hh).elim

/-- A conjugacy between distinct powers would have finite order and
would force two distinct powers of the generator to agree. -/
theorem Good.exponent_eq (hm : Good α m) (hn : Good α n)
    (hin : Function.Injective (fun k : ℕ => α^k))
    (σ τ : L →ₐ[ℚ] ℂ) (h : σ (α^m) = τ (α^n)) : m=n := by
  have hh : minpoly ℚ hm.basis.gen = minpoly ℚ hn.basis.gen := by
    rw [hm.gen,hn.gen,←minpoly.algHom_eq σ σ.injective,←minpoly.algHom_eq τ τ.injective,h]
  let e := hm.basis.equivOfMinpoly hn.basis hh
  have he : e (α^m)=α^n := by
    rw [←hm.gen,←hn.gen]
    exact PowerBasis.equivOfMinpoly_gen ..
  have hp (i : ℕ) : (e^i) (α^(m^i))=α^(n^i) := by
    induction i with
    | zero => rw [pow_zero,AlgEquiv.one_apply,pow_zero,pow_zero]
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,pow_succ,pow_mul,map_pow,ih,←pow_mul,mul_comm,
        pow_mul,map_pow,he,←pow_mul,pow_succ']
  have hz := hp (orderOf e)
  rw [pow_orderOf_eq_one,AlgEquiv.one_apply] at hz
  exact (Nat.pow_left_inj (orderOf_pos e).ne').mp (hin hz)

theorem Good.embeddings (hm : Good α m) :
    Function.Injective (fun σ : L →ₐ[ℚ] ℂ => σ (α^m)) := by
  intro σ τ he
  exact hm.basis.algHom_ext (by rw [hm.gen];exact he)

end ComplexGap.Dob


end Directions.Critical
