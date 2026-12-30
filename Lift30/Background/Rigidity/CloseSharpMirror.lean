module

public import Lift30.Background.Results.JamisonCloseDepth

/-!
# The reflection preserved by the forward semicircle of fibres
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


theorem forward_mem (hw : IsPrimitiveRoot w (2*r)) :
    x∈forward w r ↔ ∃ i∈Ico 1 r, w^i=x := by
  constructor
  · intro h
    obtain ⟨hn,ha⟩ := mem_erase.mp h
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp ha
    have he : i≠0 := by rintro rfl;exact hn (pow_zero _)
    exact ⟨_,mem_Ico.mpr ⟨by omega,hi⟩,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact positive hw hi

theorem forward_flip (hw : IsPrimitiveRoot w (2*r)) : -(forward w r)⁻¹=forward w r := by
  apply eq_of_subset_of_card_le _ (by rw [card_neg,card_inv])
  intro x hx
  rw [mem_neg',mem_inv',inv_neg,forward_mem hw] at hx
  obtain ⟨i,hi,he⟩ := hx
  have hj : r-i∈Ico 1 r := by obtain ⟨ha,hb⟩ := mem_Ico.mp hi;rw [mem_Ico];omega
  have hc := positive hw hj
  rwa [reversed hw hi,he,inv_neg,inv_inv,neg_neg] at hc

theorem forward_reciprocal (w : ℂ) (r) : forward w⁻¹ r=(forward w r)⁻¹ := by
  ext x
  rw [mem_inv',forward,forward,mem_erase,mem_erase,ne_eq,ne_eq,inv_eq_one,mem_arc,mem_arc]
  simp only [inv_pow,inv_eq_iff_eq_inv]

theorem Pair.axis (f : Pair S r d δ) (hw : IsPrimitiveRoot w (2*r))
    (hc : choices S d=forward w r) : shift (-(Neck.half δ d)) S⁻¹=S := by
  rw [shift_neg]
  have h' : Pair (-(shift (Neck.half δ d) S⁻¹)) r d δ := opposite_choice (mirror_pair f)
  apply h'.unique f
  rw [choices_neg _ f.odd,choices_half f.step,choices_inv,hc,forward_flip hw]

theorem Pair.partner (f : Pair S r d δ) (hw : IsPrimitiveRoot w (2*r))
    (hc : choices S d=forward w r) (hx : x∈S) : -(Neck.half δ d)/x∈S := by
  apply (f.axis hw hc).subset
  rw [div_eq_mul_inv]
  exact mem_shift.mpr ⟨_,by rw [mem_inv',inv_inv];exact hx,rfl⟩

end Turn.Rim

end Directions
