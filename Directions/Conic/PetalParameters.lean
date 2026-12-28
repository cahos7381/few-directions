module

public import Directions.Conic.PetalGeometry

/-!
# The odd divisor and the depth of the completed set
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


/-- The finite period partitions an incomplete example into k occupied layers. -/
def Counts (n m h k r : ℕ) :=
  0<h ∧ 2≤k ∧ n+r=k*h ∧ m=(2*k-1)*h ∧ 2*n+2*r=m+h

structure Frame (P : Finset ℂ) (F : PlaneMap) (A H X : Finset ℂˣ)
    : Prop extends Completion A H X where
  eq : P.image F=coords A
  unit : UnitSet (coords A)
  one : 1∈A
  all : A*A=restricted A
  fails : ¬FitsOrder P (lines P).card

theorem frame (he : OnEllipse P) (hm : (lines P).card+5≤2*P.card)
    (hf : ¬FitsOrder P (lines P).card) : ∃ F A H X, Frame P F A H X := by
  obtain ⟨F,A,hF,hu,h₁⟩ := as_circle he (by omega)
  have hn : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hl : (lines P).card=(restricted A).card := by
    rw [card_lines,←card_codes_affine F,hF,card_codes_units hu]
  have ha := has_all hu (by omega)
  exact ⟨F,A,(A*A).mulStabilizer,A*(A*A).mulStabilizer,
    ⟨⟨⟨1,h₁⟩,rfl,rfl,by rw [ha];omega⟩,hF,hu,h₁,ha,hf⟩⟩

namespace Frame
variable (f : Frame P F A H X)
include f

theorem sizeP : P.card=A.card := by
  rw [←card_image_of_injective P F.injective,f.eq,card_coords]

theorem sizeB : (lines P).card=(A*A).card := by
  rw [card_lines,←card_codes_affine F,f.eq,card_codes_units f.unit,f.all]

theorem proper : H.card<(A*A).card := by
  have hs : A⊆A*A := subset_mul_left A f.one
  have hh : H⊆A*A := (subset_mul_right H (hs f.one)).trans f.stable.subset
  by_contra! hl
  have he := eq_of_subset_of_card_le hh hl
  apply f.fails
  refine ⟨F,?_⟩
  rw [f.eq,f.sizeB,←he,←f.group.coords_eq_roots]
  exact coords_mono (hs.trans he.symm.subset)

theorem counts : Counts P.card (lines P).card H.card (phases H.card A).card (X.card-A.card) := by
  have hl := f.balance
  have hb := f.proper
  have hs := f.size
  have ha := card_le_card f.contain
  rw [f.sizeP,f.sizeB]
  refine ⟨f.positive,?_,by omega,?_,by omega⟩
  · by_contra! h
    have hv := Nat.mul_le_mul_right H.card (show (phases H.card A).card≤1 by omega)
    rw [one_mul] at hv
    omega
  rw [Nat.sub_mul,one_mul,mul_assoc,←hs]
  omega

end Frame

end Turn.Petals

end Directions
