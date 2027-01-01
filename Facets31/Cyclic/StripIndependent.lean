/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripResidue

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

namespace Spectrum

open IntermediateField Polynomial
variable {d : ℕ} {x y a q : ℂ}

theorem independent (hd : 0<d) (hx : Transcendental ℚ x) (hy : y≠0) :
    LinearIndependent ℚ⟮x^d⟯ (fun i : Fin d => y*x^(i:ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g he i
  obtain ⟨a,ha,P,hp⟩ := clear g
  have ht : Transcendental ℤ x := hx.restrictScalars Int.cast_injective
  have hw : ∑ j, expand ℤ d (P j)*X^(j:ℕ) = 0 := by
    apply (transcendental_iff_injective.mp ht)
    apply mul_left_cancel₀ hy
    rw [map_zero,mul_zero,map_sum,Finset.mul_sum,←mul_zero a,←he,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,expand_aeval,map_pow,aeval_X,←hp]
    change y*(a*(g j:ℂ)*x^(j:ℕ))=a*((g j:ℂ)*(y*x^(j:ℕ)))
    ring
  have hz := hp i
  rw [sections hd P hw i,map_zero] at hz
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_left ha)

theorem invert (x : ℂ) : ℚ⟮x⁻¹⟯ = ℚ⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self _ _)
  rw [adjoin_simple_le_iff]
  simpa only [inv_inv] using inv_mem (mem_adjoin_simple_self ℚ x⁻¹)

theorem phases (hd : 0<d) (hx : Transcendental ℚ x) (hy : y≠0) :
    LinearIndependent ℚ⟮(x^d)⁻¹⟯ (fun i : Fin d => y*x^(i:ℕ)) := by
  rw [invert]
  exact independent hd hx hy


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
