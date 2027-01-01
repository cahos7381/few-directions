/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Dimension.DimActions
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

variable {T : Finset Point} {p : Point} {S : Finset Chart} {U : Finset ℂ}
variable {d k n m : ℕ} {q : Fin d → ℂ}

namespace Dimension
open Fibres Real
variable {A : Finset ℂ} {e : ℕ} {ι : Type*} {v : ι → ℂ}

/-- Products of an algebraically independent tuple with exponents at most n. -/
def word (q : Fin d → ℂ) (a : Fin d → Fin (n+1)) : ℂ := ∏ i, q i ^ (a i : ℕ)

private def exponents (a : Fin d → Fin (n+1)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))

private theorem exponents_inj : Function.Injective (exponents (d:=d) (n:=n)) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

theorem word_independent (hv : AlgebraicIndependent ℚ q) (n : ℕ) :
    LinearIndependent ℚ (word (n:=n) q) := by
  have h := (MvPolynomial.basisMonomials (Fin d) ℚ).linearIndependent.map'
    (MvPolynomial.aeval q).toLinearMap (LinearMap.ker_eq_bot.mpr hv)
  rw [MvPolynomial.coe_basisMonomials] at h
  have y := h.comp exponents (exponents_inj (d:=d) (n:=n))
  convert y using 1
  funext a
  change _ = MvPolynomial.aeval q (MvPolynomial.monomial (exponents a) (1:ℚ))
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp [word, exponents]

private theorem act_one (A : Finset ℂ) : Action A 0 1 := by
  exact ⟨0, one_ne_zero, by simpa [Function.id_def] using Near.refl A⟩

private theorem act_mul {a b : ℂ} (ha : Action A n a) (hb : Action A m b) :
    Action A (n+m) (a*b) := by
  obtain ⟨u, hu, hf⟩ := ha
  obtain ⟨w, hw, hg⟩ := hb
  refine ⟨a*w+u, mul_ne_zero hu hw, ?_⟩
  have hc := hf.comp hg
  simpa only [Function.comp_def, mul_add, mul_assoc, add_assoc] using hc

private theorem act_pow {a : ℂ} (ha : Action A e a) (n : ℕ) :
    Action A (n*e) (a^n) := by
  induction n with
  | zero => simpa using act_one A
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact act_mul ih ha

private theorem act_prod (hq : ∀ i, Action A e (q i)) (a : Fin d → Fin (n+1))
    (s : Finset (Fin d)) : Action A (s.card*n*e) (∏ i ∈ s, q i ^ (a i : ℕ)) := by
  induction s using Finset.induction_on with
  | empty => simpa using act_one A
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_mul, add_comm]
    obtain ⟨u, hu, hf⟩ := act_pow (hq i) (a i)
    exact act_mul ⟨u, hu, hf.mono (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (a i).isLt))⟩ ih

theorem word_action (hq : ∀ i, Action A e (q i)) (a : Fin d → Fin (n+1)) :
    Action A (d*n*e) (word q a) := by
  simpa [word] using act_prod hq a univ

/-- Independent affine multipliers force a logarithmic cost on approximate translations. -/
theorem box (ha : A.Nonempty) (hv : AlgebraicIndependent ℚ q) (hq : ∀ i, Action A e (q i))
    {t : ℂ} (ht : t ≠ 0) (hs : Step A m t) (hk : m ≤ A.card)
    (hc : 2*(d*n*e) ≤ A.card) :
    ((n:ℝ)+1)^d * (log ((A.card:ℝ)/m)-1) ≤ 2 * log A.card := by
  simpa [Fintype.card_fun] using ranks ha ht hs hk hc (word_independent hv n) univ
    (fun i _ => word_action hq i)

end Dimension

end ComplexGap


end Directions.Critical
