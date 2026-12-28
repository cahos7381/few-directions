module

public import Directions.Conic.TypeInverse

/-!
# The square of the paired run remembers the full unsigned arc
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


theorem square_image (hl : q≤p) :
    (twinSet w (-1) p q).image (·^2)=arc (w^2) p := by
  ext x
  rw [mem_image,mem_arc]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact ⟨i,hi,by rw [←pow_mul,mul_comm,pow_mul]⟩
    exact ⟨i,by omega,by rw [mul_pow,neg_sq,one_pow,one_mul,←pow_mul,mul_comm,pow_mul]⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,mem_twinSet.mpr (.inl ⟨i,hi,rfl⟩),by rw [←pow_mul,mul_comm,pow_mul]⟩

theorem paired_iff (hl : q≤p) (ht : p≤q+1) :
    x∈twinSet w (-1) p q ↔ x^2∈arc (w^2) q ∨ (p=q+1 ∧ x=w^q) := by
  rw [mem_twinSet,mem_arc]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · by_cases hv : i<q
      · exact .inl ⟨i,hv,by rw [←pow_mul,mul_comm,pow_mul]⟩
      exact .inr ⟨by omega,by rw [show i=q by omega]⟩
    exact .inl ⟨i,hi,by rw [mul_pow,neg_sq,one_pow,one_mul,←pow_mul,mul_comm,pow_mul]⟩
  rintro (⟨i,hi,he⟩|⟨hh,rfl⟩)
  · rw [←pow_mul,mul_comm,pow_mul] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact .inl ⟨i,by omega,h⟩
    exact .inr ⟨i,hi,by rw [h,neg_one_mul,neg_neg]⟩
  exact .inl ⟨q,by omega,rfl⟩

end Turn.Shapes

end Directions
