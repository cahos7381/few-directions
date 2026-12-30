module

public import Lift30.Background.Groups.BeadWord

/-!
# The involutions become reversal and reversed complementation
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def Symm (r : ℕ) (b : Bool) (L : Finset ℕ) :=
  ∀ i∈Ico 1 r, (i∈L ↔ (r-i∈L ↔ b=true))

def swap (b : Bool) (U : Finset ℂ) : Finset ℂ := if b then -U⁻¹ else -U

theorem swap_slice (b : Bool) (s : Slice U r) : Slice (swap b U) r := by
  cases b
  · exact slice_neg s
  exact slice_neg (slice_inv s)

theorem reversed (hw : IsPrimitiveRoot w (2*r)) (hi : i∈Ico 1 r) :
    w^(r-i)= -(w^i)⁻¹ := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  rw [pow_sub₀ _ (hw.ne_zero (by omega)) hb.le,half_neg hw (by omega),neg_one_mul]

theorem swap_at (hw : IsPrimitiveRoot w (2*r)) (s : Slice U r) (hi : i∈Ico 1 r) (b : Bool) :
    i∈word w r (swap b U) ↔ (r-i∈word w r U ↔ b=true) := by
  have hj : r-i∈Ico 1 r := by obtain ⟨ha,hb⟩ := mem_Ico.mp hi;rw [mem_Ico];omega
  rw [word_at hi,word_at hj,reversed hw hi]
  cases b
  · have hv := (open_choice hw s.width).sub (positive hw hj)
    rw [reversed hw hi] at hv
    simp only [swap,Bool.false_eq_true,ite_false,mem_neg',iff_false]
    have hh := s.pick _ hv
    rw [inv_neg,inv_inv] at hh
    refine ⟨fun h h' => s.avoid _ h (by rw [inv_neg];exact h'),fun h => hh.resolve_left h⟩
  simp [swap,mem_neg',mem_inv',inv_neg]

theorem swap_iff (hw : IsPrimitiveRoot w (2*r)) (s : Slice U r) (b) :
    swap b U=U ↔ Symm r b (word w r U) := by
  constructor
  · intro he i hi
    have ht := swap_at hw s hi b
    rwa [he] at ht
  intro h
  apply word_inj hw (swap_slice b s) s
  ext i
  by_cases hi : i∈Ico 1 r
  · exact (swap_at hw s hi b).trans (h i hi).symm
  simp [word,hi]

end Turn.Neck

end Directions
