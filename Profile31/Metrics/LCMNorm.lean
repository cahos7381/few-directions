/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Metrics.LCMGrid
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Separation of integral differences in the full set of archimedean embeddings. -/

namespace ComplexGap

namespace LocalSize

variable {K : Type*} [Field K] [NumberField K] (φ : K →ₐ[ℚ] ℂ) {x : K}
  {S : Finset ℂ} {m n H : ℕ}

abbrev Emb (K : Type*) [Field K] [NumberField K] := K →ₐ[ℚ] ℂ

theorem integer_norm (h : IsIntegral ℤ x) (hx : x≠0) :
    1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := by
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ h)
  have hn : a≠0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (Algebra.norm_ne_zero_iff.mpr hx) ha.symm
  rw [←ha,←IsScalarTower.algebraMap_apply,algebraMap_int_eq]
  change 1≤‖(a:ℂ)‖
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

include φ in
theorem tiny (h : IsIntegral ℤ x) (hs : ∀ σ : Emb K, ‖σ x‖<1) : x=0 := by
  by_contra hn
  have hl := integer_norm h hn
  rw [Algebra.norm_eq_prod_embeddings,
    ←mul_prod_erase univ (fun σ : Emb K => σ x) (mem_univ φ),norm_mul,norm_prod] at hl
  have hu : (∏ σ ∈ univ.erase φ, ‖σ x‖) ≤ 1 := by
    apply le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun σ _ => (hs σ).le))
    simp
  exact (hs φ).not_ge (hl.trans (mul_le_of_le_one_right (norm_nonneg _) hu))

include φ in
theorem packed (t : S → K) (hi : Function.Injective t)
    (h : ∀ a b, IsIntegral ℤ (t a-t b) ∧ ∀ σ : Emb K, ‖σ (t a-t b)‖ ≤ (m:ℝ)) :
    S.card ≤ (4*m+1)^(2*Fintype.card (Emb K)) := by
  by_cases hS : S.Nonempty
  · obtain ⟨a,ha⟩ := hS
    let u : S := ⟨a,ha⟩
    let f : S → Emb K → Grid.Colour m := fun x σ => Grid.label m 1 (σ (t x-t u))
    have hf : Function.Injective f := by
      intro x y he
      apply hi
      apply sub_eq_zero.mp
      apply tiny φ (h x y).1
      intro σ
      have he' := congrFun he σ
      have hu := Grid.short (m:=m) (R:=1) (by norm_num)
        (by simpa using (h x u).2 σ) (by simpa using (h y u).2 σ) he'
      rw [←map_sub,sub_sub_sub_cancel_right] at hu
      exact hu
    rw [←Grid.count,←Fintype.card_coe S]
    exact Fintype.card_le_of_injective f hf
  simp [not_nonempty_iff_eq_empty.mp hS]

theorem poly (d H : ℕ) (hn : 1≤n) :
    (4*(2*n*H)+1)^(2*d) ≤ (n+1)^((8*H+2)*(2*d)) := by
  have hh : 8*H+1 ≤ (n+1)^(8*H+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_mul (n+1) (8*H+2)]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (8*H+1)*(n+1) := by nlinarith
    _ ≤ (n+1)^(8*H+1)*(n+1) := Nat.mul_le_mul_right _ hh
    _ = (n+1)^(8*H+2) := (pow_succ _ _).symm

end LocalSize

end ComplexGap

end Directions.Critical
