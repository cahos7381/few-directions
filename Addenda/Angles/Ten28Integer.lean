module

public import Addenda.Angles.Ten28Probe

/-!
# Integrality of the candidate reflection axis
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

theorem integral_cubic (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hc : IsIntegral ℤ c)
    (he : z^3-a*z^2+b*z-c = 0) : IsIntegral ℤ z := by
  let A := integralClosure ℤ ℂ
  let x : A := ⟨a,ha⟩
  let y : A := ⟨b,hb⟩
  let w : A := ⟨c,hc⟩
  apply isIntegral_trans (A := A)
  refine ⟨X^3+(C (-x)*X^2 + C y*X + C (-w)),monic_X_pow_add (by compute_degree!),?_⟩
  change aeval z (X^3+(C (-x)*X^2 + C y*X + C (-w))) = 0
  simp only [map_add,map_mul,map_pow,aeval_C,aeval_X,map_neg]
  change z^3 + (-a*z^2 + b*z + -c) = 0
  linear_combination he

theorem integral_move (σ : ℂ ≃+* ℂ) (hz : IsIntegral ℤ z) : IsIntegral ℤ (σ z) :=
  IsIntegral.map σ.toIntAlgEquiv hz

theorem integral_axis (ha : a ≠ 0) (hd : d ≠ 0) (hg : (test a b c d e f).Good) :
    IsIntegral ℤ (c/a) := by
  obtain ⟨_,h₄,h₂,_,h₀⟩ := hg
  exact integral_cubic h₄ h₂ h₀ (cubic ha hd)

end Directions.Ten28
