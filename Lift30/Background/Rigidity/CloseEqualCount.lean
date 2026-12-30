module

public import Lift30.Background.Rigidity.CloseEqualTriple

/-!
# Counting the exceptional semicircle classes by Euler's totient
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


def fewClasses (r d : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ S δ j, Pair S r d δ ∧ j<2*d ∧ Attained S j ∧ affineClass S=C}

theorem top_step (ht : δ∈tops d) : IsPrimitiveRoot δ d :=
  IsPrimitiveRoot.iff_orderOf.mpr (mem_filter.mp ht).2

theorem top_unique (ho : Odd d) (hδ : δ∈tops d) (hβ : β∈tops d)
    (he : β=δ ∨ β=δ⁻¹) : δ=β := by
  rcases he with h|h
  · exact h.symm
  obtain ⟨hv,hv'⟩ := mem_filter.mp (mem_filter.mp hδ).1
  have hx := (mem_filter.mp (mem_filter.mp hβ).1).2
  rw [h,Pentagon.inv_im ho hv] at hx
  exact ((neg_neg_of_pos hv').not_gt hx).elim

theorem few_bij (hr : 1<r) (hd : 1<d) (ho : Odd d) :
    Set.BijOn (fun z => affineClass (crown r d z)) ↑(tops d) (fewClasses r d) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact ⟨_,_,d+1,crown_pair hr hd ho (top_step hz),by omega,
      crown_min hr hd ho (top_step hz),rfl⟩
  · intro x hx y hy he
    exact top_unique ho hx hy ((crown_ratio hr hd ho (top_step hx) (top_step hy)).mp he)
  rintro _ ⟨S,δ,j,f,hj,ha,rfl⟩
  have he := f.class_of_consecutive hr (f.short hr hj ha)
  rcases Neck.oriented hd ho f.step with h|h
  · exact ⟨δ,h,he.symm⟩
  exact ⟨_,h,((crown_ratio hr hd ho f.step f.step.inv).mpr (.inr rfl)).symm.trans he.symm⟩

theorem few_count (hr : 1<r) (hd : 1<d) (ho : Odd d) :
    (fewClasses r d).ncard=d.totient/2 := by
  rw [←(few_bij hr hd ho).ncard_eq,Set.ncard_coe_finset]
  exact EvenRim.order_count ho dvd_rfl (by omega)

end Turn.Rim

end Directions
