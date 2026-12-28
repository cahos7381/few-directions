module

public import Directions.Conic.FormOverlap

/-!
# When a cross label is also internal, the two runs concatenate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem glue (p q : ℕ) (g : ℂ) : twinSet g (g^p) p q=arc g (p+q) := by
  ext x
  rw [mem_twinSet,mem_arc]
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    exact ⟨p+j,by omega,pow_add ..⟩
  rintro ⟨j,hj,rfl⟩
  by_cases hh : j<p
  · exact .inl ⟨j,hh,rfl⟩
  exact .inr ⟨j-p,by omega,by rw [←pow_add,Nat.add_sub_of_le (by omega)]⟩

theorem swap_runs (hc : c≠0) :
    (twinSet g c p q).image (multiplyBy _ (inv_ne_zero hc)) = twinSet g c⁻¹ q p := by
  ext x
  rw [mem_image,mem_twinSet]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · exact .inr ⟨_,hj,rfl⟩
    exact .inl ⟨j,hj,by rw [multiplyBy_apply,inv_mul_cancel_left₀ hc]⟩
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact ⟨_,mem_twinSet.mpr (.inr ⟨j,hj,rfl⟩),by rw [multiplyBy_apply,inv_mul_cancel_left₀ hc]⟩
  exact ⟨_,mem_twinSet.mpr (.inl ⟨j,hj,rfl⟩),rfl⟩

end Turn.Shapes

end Directions
