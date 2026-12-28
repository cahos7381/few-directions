module

public import Directions.Conic.FormCases

/-!
# Reflecting shifted antipodal arcs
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


theorem flip (hg : ‖g‖=1) (hi : i≤q) :
    Symmetry.reflection (g^q) (g^i)=g^(q-i) := by
  rw [Symmetry.reflection_apply (pow_ne_zero q (unit_ne hg))]
  conv_lhs => lhs;rw [←Nat.sub_add_cancel hi,pow_add]
  rw [mul_assoc,unit_conj (by rw [norm_pow,hg,one_pow]),mul_one]

theorem flip_neg (hg : ‖g‖=1) (hi : i<q) :
    Symmetry.reflection (g^q) (-g * g^i)=(-1)*g^(q-1-i) := by
  rw [neg_mul,←pow_succ',Symmetry.reflection_apply (pow_ne_zero q (unit_ne hg)),
    map_neg,mul_neg,←Symmetry.reflection_apply (pow_ne_zero q (unit_ne hg)),
    flip hg (by omega),neg_one_mul,show q-(i+1)=q-1-i by omega]

theorem shifted (hg : ‖g‖=1) (hl : p=q+1) :
    (twinSet g (-g) p q).image (Symmetry.reflection (g^q))=twinSet g (-1) p q := by
  ext x
  rw [mem_image,mem_twinSet]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases mem_twinSet.mp hy with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
    · exact .inl ⟨q-j,by omega,(flip hg (by omega)).symm⟩
    exact .inr ⟨q-1-j,by omega,(flip_neg hg hj).symm⟩
  rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
  · exact ⟨_,mem_twinSet.mpr (.inl ⟨q-j,by omega,rfl⟩),by
      rw [flip hg (by omega),show q-(q-j)=j by omega]⟩
  exact ⟨_,mem_twinSet.mpr (.inr ⟨q-1-j,by omega,rfl⟩),by
    rw [flip_neg hg (by omega),show q-1-(q-1-j)=j by omega]⟩

end Turn.Shapes

end Directions
