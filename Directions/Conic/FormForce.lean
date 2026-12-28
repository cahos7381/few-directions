module

public import Directions.Conic.FormNormal

/-!
# Exclude small orders in either normal form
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


theorem twin_root (hj : 0<j) (he : (g^2)^j=1) :
    twinSet g (-1) p q⊆roots (2*j) := by
  have hg : g^(2*j)=1 := (pow_mul ..).trans he
  intro x hx
  rcases mem_twinSet.mp hx with ⟨i,-,rfl⟩|⟨i,-,rfl⟩
  · exact power_root (by omega) hg _
  rw [mem_roots (by omega),mul_pow,(mem_roots (by omega)).mp (power_root (by omega) hg i),
    pow_mul,neg_sq,one_pow,one_pow,one_mul]

theorem Model.either (o : Model (P.image F) g c p q) : Single P ∨ Paired P := by
  have hv := o.size
  rw [card_image_of_injective _ F.injective] at hv
  have hu := o.upper
  have hl := o.lower
  obtain ⟨L,w,hw,h|h⟩ := o.normal
  · refine .inl ⟨L,w,hw,?_,by rw [hv,h]⟩
    intro j hj ht he
    apply o.order j hj (by omega)
    refine ⟨F.symm.trans L,?_⟩
    suffices P.image L⊆roots j by simpa [image_image,Function.comp_def] using this
    rw [h]
    intro x hx
    obtain ⟨i,-,rfl⟩ := mem_arc.mp hx
    exact power_root hj he i
  refine .inr ⟨L,w,hw,?_,by rw [h,show (P.card+1)/2=p by omega,show P.card/2=q by omega]⟩
  intro j hj ht he
  apply o.order (2*j) (by omega) (by omega)
  refine ⟨F.symm.trans L,?_⟩
  suffices P.image L⊆roots (2*j) by simpa [image_image,Function.comp_def] using this
  rw [h]
  exact twin_root hj he

end Turn.Shapes

end Directions
