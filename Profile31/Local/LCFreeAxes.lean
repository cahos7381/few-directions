/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCIndependent
public import Profile31.Dimension.DimActions

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace LocalSize

/-! Independent vectors and independent powers give a rectangular array
of rationally independent translation directions. -/

open IntermediateField
variable {d H n D P : ℕ} {q : ℂ} {v : Fin d → ℂ}

open Polynomial

theorem independent_powers (ht : Transcendental ℚ q) (n : ℕ) :
    LinearIndependent ℚ (fun i : Fin n => q^(i:ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h j
  let p := ∑ i : Fin n, C (g i)*X^(i:ℕ)
  have hh : aeval q p = 0 := by
    simpa [p,Rat.smul_def] using h
  have hz : p=0 := (transcendental_iff_injective.mp ht) (by rw [hh,map_zero])
  have hv := congrArg (fun a : ℚ[X] => a.coeff (j:ℕ)) hz
  simpa [p,coeff_C_mul_X_pow,Fin.val_inj] using hv

def doubleAxis (q : ℂ) (v : Fin d → ℂ) (n : ℕ) (ij : Fin d × Fin n) :=
  q^(ij.2:ℕ) * v ij.1

theorem free_axes (ht : Transcendental ℚ q) (hv : LinearIndependent ℚ⟮q⟯ v) (n : ℕ) :
    LinearIndependent ℚ (doubleAxis q v n) := by
  obtain ⟨C⟩ := coordinates hv
  rw [Fintype.linearIndependent_iff]
  intro g h ij
  rw [Fintype.sum_prod_type] at h
  have hh (j : Fin n) : ∑ i, g (i,j) • doubleAxis q v n (i,j) =
      ∑ i, ((g (i,j):ℂ) * q^(j:ℕ)) * v i := by
    simp only [doubleAxis,Rat.smul_def,mul_assoc]
  have hx (i : Fin d) (j : Fin n) : (g (i,j):ℂ) * q^(j:ℕ) ∈ ℚ⟮q⟯ := by
    exact mul_mem (by simp)
      (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [sum_comm] at h
  simp_rw [hh] at h
  have hm := congrArg (C.get ij.1) h
  rw [map_sum,map_zero] at hm
  have he (j : Fin n) :
      C.get ij.1 (∑ i, (g (i,j):ℂ) * q^(j:ℕ) * v i) = g (ij.1,j) • q^(j:ℕ) := by
    rw [map_sum,sum_eq_single ij.1]
    · rw [C.scalar _ (hx _ _),C.basis,ite_eq_left rfl,mul_one,Rat.smul_def]
    · intro i _ hi
      rw [C.scalar _ (hx _ _),C.basis,ite_eq_right (Ne.symm hi),mul_zero]
    simp
  simp_rw [he] at hm
  exact Fintype.linearIndependent_iff.mp (independent_powers ht n)
    (fun j => g (ij.1,j)) hm ij.2

end LocalSize

end ComplexGap

end Directions.Critical
