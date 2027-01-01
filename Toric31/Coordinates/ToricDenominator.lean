/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates
public import Facets31.Labels.LabelAxes
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Common polynomial denominators for finitely many coefficients. -/

namespace ComplexGap

namespace Toric

open Label MvPolynomial

variable {d f : ℕ} {q : Fin d → ℂ} {ζ : ℂ} {ι : Type*} [Fintype ι]

theorem fractional (x : field q) :
    ∃ g h : MvPolynomial (Fin d) ℚ, aeval q h≠0 ∧ aeval q g=aeval q h*(x:ℂ) := by
  obtain ⟨g,h,he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ q _).mp x.property
  by_cases hz : aeval q h=0
  · rw [hz,div_zero] at he
    exact ⟨0,1,by simp,by simp [he]⟩
  exact ⟨g,h,hz,by rw [he,mul_div_cancel₀ _ hz]⟩

theorem polynomial_denominator (x : ι → field q) :
    ∃ t : ℂ,t≠0 ∧ ∃ g : ι → MvPolynomial (Fin d) ℚ,
      ∀ i, aeval q (g i)=t*(x i:ℂ) := by
  choose r s hs he using fun i => fractional (x i)
  let t := ∏ i,aeval q (s i)
  refine ⟨t,prod_ne_zero_iff.mpr (fun i _ => hs i),
    fun i => (∏ j∈univ.erase i,s j)*r i, fun i => ?_⟩
  rw [map_mul,map_prod,he,←mul_assoc,mul_comm _ (aeval q (s i)),
    mul_prod_erase _ (fun i => aeval q (s i)) (mem_univ i)]

theorem evaluate_lift (q : Fin d → ℂ) (g : MvPolynomial (Fin d) ℚ) :
    aeval q (MvPolynomial.map (algebraMap ℚ (algebraicClosure ℚ ℂ)) g)=aeval q g := by
  rw [aeval_def,aeval_def]
  simp only [eval₂_map,←IsScalarTower.algebraMap_eq]

end Toric

end ComplexGap

end Directions.Critical
