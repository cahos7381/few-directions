module

public import Directions.Conic.TypeSquare

/-!
# Changing the sign of the paired step preserves the affine class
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


theorem sign_paired (hl : q≤p) (ht : p≤q+1) :
    affineClass (twinSet w (-1) p q)=affineClass (twinSet (-w) (-1) p q) := by
  let F := multiplyBy _ (pow_ne_zero q (neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0)))
  apply affineClass_eq_iff.mpr
  refine ⟨F,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := F.surjective x
  have h₁ : (F y)^2=y^2 := by
    dsimp [F]
    rw [mul_pow,←pow_mul,mul_comm q,pow_mul,neg_sq,one_pow,one_pow,one_mul]
  have h₂ : (-w)^q=F (w^q) := by
    dsimp [F]
    rw [←mul_pow,neg_one_mul]
  simp only [mem_image,F.injective.eq_iff,exists_eq_right]
  rw [paired_iff hl ht,paired_iff hl ht,h₁,neg_sq,h₂,F.injective.eq_iff]

theorem paired_of_sq (hg : ‖g‖=1) (hl : q≤p) (ht : p≤q+1)
    (he : w^2=g^2 ∨ w^2=(g^2)⁻¹) :
    affineClass (twinSet w (-1) p q)=affineClass (twinSet g (-1) p q) := by
  have h (v : ℂ) (hv : w^2=v^2) :
      affineClass (twinSet w (-1) p q)=affineClass (twinSet v (-1) p q) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with he|he
    · rw [he]
    rw [he]
    exact (sign_paired hl ht).symm
  rcases he with he|he
  · exact h g he
  rw [←inv_pow] at he
  exact (h _ he).trans (inverse_paired hg).symm

end Turn.Shapes

end Directions
