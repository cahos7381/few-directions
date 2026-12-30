module

public import Addenda.Angles.Ten28Integer

/-!
# An algebraic integer with every conjugate in the open unit disk
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions.Ten28

variable {h : ℕ} {S : Finset (ℂ × ℂ)} {d e f D : ℂ}
variable {z w : ℂ} {σ : ℂ ≃+* ℂ}
variable {a b c r t u v : ℂ}
variable {x y k : ℂ} {Y : Finset ℂ}


open Polynomial

theorem small_product (U : Multiset ℂ) (h : ∀ z ∈ U, ‖z‖ < 1) :
    ‖U.prod‖ ≤ 1 ∧ (U ≠ 0 → ‖U.prod‖ < 1) := by
  induction U using Multiset.induction_on with
  | empty => simp
  | @cons z U ih =>
    obtain ⟨hz,hu⟩ := Multiset.forall_mem_cons.mp h
    have hh : ‖(z ::ₘ U).prod‖ < 1 := by
      rw [Multiset.prod_cons,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg z) (ih hu).1).trans_lt hz
    exact ⟨hh.le, fun _ => hh⟩

theorem lower_integer (hi : IsIntegral ℤ z) (hz : z ≠ 0) :
    1 ≤ ‖((minpoly ℚ z).map (algebraMap ℚ ℂ)).coeff 0‖ := by
  have he : minpoly ℚ z = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ z) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ ℂ hi
  have hq : IsIntegral ℚ z := hi.tower_top
  have hn : (minpoly ℤ z).coeff 0 ≠ 0 := by
    intro hh
    apply minpoly.coeff_zero_ne_zero hq hz
    rw [he,coeff_map,hh,map_zero]
  rw [he,coeff_map,coeff_map]
  change 1 ≤ ‖(algebraMap ℚ ℂ) (((minpoly ℤ z).coeff 0 : ℤ) : ℚ)‖
  rw [map_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

theorem small (hi : IsIntegral ℤ z) (hb : ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ < 1) : z = 0 := by
  by_contra hz
  have hq : IsIntegral ℚ z := hi.tower_top
  let P := (minpoly ℚ z).map (algebraMap ℚ ℂ)
  have hm : P.Monic := (minpoly.monic hq).map _
  have hh : z ∈ P.roots := by
    rw [Polynomial.mem_roots hm.ne_zero,Polynomial.IsRoot]
    unfold P
    rw [eval_map,←aeval_def,minpoly.aeval]
  have hs : ∀ w ∈ P.roots, ‖w‖ < 1 := by
    intro w hw
    have he : minpoly ℚ z = minpoly ℚ w := by
      apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hq) _ (minpoly.monic hq)
      rw [aeval_def,←eval_map]
      exact (Polynomial.mem_roots hm.ne_zero).mp hw
    obtain ⟨τ,rfl⟩ := extend (isAlgebraic_iff_isIntegral.mpr hq) he
    exact hb τ
  have hl : 1 ≤ ‖P.coeff 0‖ := lower_integer hi hz
  rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hm,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul] at hl
  exact ((small_product P.roots hs).2 (fun h => by simp [h] at hh)).not_ge hl

end Directions.Ten28
