/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixTranscendental

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Mixed

open MvPolynomial

variable {d f : ℕ} {q : Fin d → ℂ} {ζ τ : ℂ} {ι : Type*} [Fintype ι]
variable {K : IntermediateField ℚ ℂ}

theorem phase_integral (K : IntermediateField ℚ ℂ) (hf : 0<f)
    (hζ : IsPrimitiveRoot ζ f) : IsIntegral K ζ :=
  (hζ.isIntegral hf).tower_top

theorem phase_positive (K : IntermediateField ℚ ℂ) (hf : 0<f)
    (hζ : IsPrimitiveRoot ζ f) : 0<(minpoly K ζ).natDegree :=
  minpoly.natDegree_pos (phase_integral K hf hζ)

theorem phase_independent (hi : AlgebraicIndependent K q) (hf : 0<f)
    (hζ : IsPrimitiveRoot ζ f) :
    LinearIndependent (IntermediateField.adjoin K (Set.range q))
      (fun i : Fin (minpoly K ζ).natDegree => ζ^i.val) :=
  algebraic_independent_over_field hi
    (fun i => (phase_integral K hf hζ).isAlgebraic.pow i.val) (linearIndependent_pow (K:=K) ζ)

open Polynomial in
theorem phase_span (K : IntermediateField ℚ ℂ) (hf : 0<f) (hζ : IsPrimitiveRoot ζ f)
    (hτ : τ^f=1) :
    τ∈Submodule.span K (Set.range (fun i : Fin (minpoly K ζ).natDegree => ζ^i.val)) := by
  have : NeZero f := ⟨hf.ne'⟩
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hτ
  have he := congrArg (Polynomial.aeval ζ)
    (modByMonic_add_div (Polynomial.X^i) (minpoly K ζ))
  rw [map_add,map_mul,minpoly.aeval,zero_mul,add_zero,map_pow,Polynomial.aeval_X] at he
  have hd := natDegree_modByMonic_lt (Polynomial.X^i)
    (minpoly.monic (phase_integral K hf hζ)) (minpoly.ne_one K ζ)
  rw [←he,aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hd⟩,rfl⟩

end Mixed

end ComplexGap


end Directions.Critical
