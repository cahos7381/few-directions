/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An integer polynomial in both r and its inverse is integral. -/

namespace ComplexGap

namespace LocalSize

open Polynomial

variable {K : Type*} [Field K] {r x : K}

/-- The intersection of the two one-sided rings consists of algebraic integers. -/
theorem two_sided_integral (hr : r≠0)
    (h : x ∈ Algebra.adjoin ℤ ({r} : Set K))
    (h' : x ∈ Algebra.adjoin ℤ ({r⁻¹} : Set K)) : IsIntegral ℤ x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h h'
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := h'
  change aeval r f=x at hf
  change aeval r⁻¹ g=x at hg
  let m := f.natDegree
  let n := g.natDegree
  let B := (range (m+n+1)).image (fun i => r^i)
  let N := Submodule.span ℤ (↑B : Set K)
  have hp : ∀ i≤m+n, r^i∈N := by
    intro i hi
    exact Submodule.subset_span (show r^i∈B from
      mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  have hn : N ≠ ⊥ :=
    N.ne_bot_iff.mpr ⟨r^0,hp 0 (by omega),pow_ne_zero _ hr⟩
  apply isIntegral_of_smul_mem_submodule N hn (Submodule.fg_span B.finite_toSet)
  have hb : ∀ i≤m+n, x*r^i∈N := by
    intro i hi
    by_cases he : i≤n
    · rw [←hf,aeval_eq_sum_range,sum_mul]
      apply N.sum_mem
      intro j hj
      have hj' : j≤m := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [smul_mul_assoc,←pow_add]
      exact N.smul_mem _ (hp _ (by omega))
    rw [←hg,aeval_eq_sum_range,sum_mul]
    apply N.sum_mem
    intro j hj
    have hj' : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [smul_mul_assoc,inv_pow,mul_comm (r^j)⁻¹,←pow_sub₀ r hr (by omega : j ≤ i)]
    exact N.smul_mem _ (hp _ (by omega))
  intro y hy
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show a∈B from ha)
    exact hb i (Nat.le_of_lt_succ (mem_range.mp hi))
  | zero => rw [smul_zero];exact N.zero_mem
  | add a b _ _ ha hb' => rw [smul_add];exact N.add_mem ha hb'
  | smul a y _ hy => rw [smul_comm];exact N.smul_mem a hy

end LocalSize

end ComplexGap

end Directions.Critical
