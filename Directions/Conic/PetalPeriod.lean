module

public import Directions.Conic.JamisonAngles

/-!
# The number of missing vertices after completing the periods
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


/-- Complete the cosets of the rotational stabilizer of the direction labels. -/
structure Completion (A H X : Finset ℂˣ) : Prop where
  nonempty : A.Nonempty
  period : H=(A*A).mulStabilizer
  fill : X=A*H
  small : (A*A).card<2*A.card

namespace Completion

variable (o : Completion A H X)
include o

theorem group : IsFiniteSubgroup H := o.period.symm ▸ period_group (o.nonempty.mul o.nonempty)

theorem contain : A⊆X := by rw [o.fill];exact subset_mul_left A o.group.one_mem

theorem closed : X*H=X := by rw [o.fill,mul_assoc,o.group.mul_self]

theorem stable : A*A*H=A*A := by
  rw [o.period,mul_mulStabilizer_eq_self (o.nonempty.mul o.nonempty)]

theorem product : X*X=A*A := by
  rw [o.fill,mul_mul_mul_comm,o.group.mul_self,o.stable]

theorem kneser : 2*X.card≤(A*A).card+H.card := by
  rw [o.fill,o.period,two_mul]
  exact card_mul_stabilizer_add_le o.nonempty o.nonempty

theorem positive : 0<H.card := card_pos.mpr o.group.nonempty

theorem size : X.card=(phases H.card A).card*H.card := o.fill ▸ phases_card o.group A

theorem balance : (A*A).card + H.card = 2*X.card := by
  have he : (A*A).card=(phases H.card (A*A)).card*H.card :=
    (congrArg Finset.card o.stable).symm.trans (phases_card o.group (A*A))
  have hu : (A*A).card<2*X.card :=
    o.small.trans_le (Nat.mul_le_mul_left 2 (card_le_card o.contain))
  apply le_antisymm _ o.kneser
  rw [he,o.size,←Nat.succ_mul,←mul_assoc]
  rw [he,o.size,←mul_assoc] at hu
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right hu)

theorem gap : H.card=(2*A.card-(A*A).card)+2*(X.card-A.card) := by
  have := o.balance
  have := card_le_card o.contain
  have := o.small
  omega

theorem orbit (hx : x∈X) : translate x H⊆X := (translate_subset_mul hx).trans o.closed.subset

theorem symmetry (he : ∀ x∈X, d*x∈X) : d∈H := by
  rw [o.period,← o.product]
  rw [mem_mulStabilizer_iff ((o.nonempty.mono o.contain).mul (o.nonempty.mono o.contain))]
  have ht : d • (X*X)=translate d (X*X) := by
    ext
    rw [mem_smul_finset,mem_translate_iff]
    rfl
  rw [ht]
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_translate ..).ge
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [←mul_assoc]
  exact mul_mem_mul (he x hx) hy

end Completion

end Turn.Petals

end Directions
