module

public import Lift30.Background.Groups.BeadFold

/-!
# Explicit counts of ordinary palindromes and reversed complements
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
theorem count_swap (hr : 0<r) (b' : Bool) :
    ((allSlices r).filter fun U => swap b' U=U).card=
      if b'=true ∨ Odd r then 2^(r/2) else 0 := by
  obtain ⟨w,hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w (2*r) :=
    ⟨_,Complex.isPrimitiveRoot_exp (2*r) (by omega)⟩
  split
  · rename_i h
    have he : (front r).powerset.card=2^(r/2) := by rw [card_powerset,front,Nat.card_Ico];simp
    rw [←he]
    refine card_bij (fun U _ => word w r U∩front r)
      (fun _ _ => mem_powerset.mpr inter_subset_right) ?_ ?_
    · intro U hu V hv heq
      simp only [mem_filter,slices_mem] at hu hv
      have hu' := recover_fold (K:=word w r U) (filter_subset _ _) ((swap_iff hw hu.1 b').mp hu.2)
      have hv' := recover_fold (K:=word w r V) (filter_subset _ _) ((swap_iff hw hv.1 b').mp hv.2)
      exact word_inj hw hu.1 hv.1 (hu'.symm.trans (by rw [heq,hv']))
    intro K hk
    obtain ⟨U,s,heq⟩ := word_surj hw hr (show unfoldWord r b' K⊆Ico 1 r from filter_subset ..)
    refine ⟨U,mem_filter.mpr ⟨slices_mem.mpr s,(swap_iff hw s b').mpr ?_⟩,?_⟩
    · rw [heq]
      exact second_half h _
    rw [heq,first_half hr (mem_powerset.mp hk)]
  rename_i h
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro U hu
  simp only [mem_filter,slices_mem] at hu
  exact h (fixed_center_word hr ((swap_iff hw hu.1 b').mp hu.2))

def necklaces (r : ℕ) := if r=1 then 1 else
  (2^(r-1) + 2^(r/2) + (if Odd r then 2^(r/2) else 0)) / 4

theorem forms_count (hr : 0<r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d)
    (hc : 4≤r*d) : (forms (2*r*d) δ).card=necklaces r := by
  have hf := four hr hd ho hg hc
  rw [count_slices hr] at hf
  have hp := count_swap hr true
  have ha := count_swap hr false
  simp only [swap,ite_true,Bool.false_eq_true,ite_false,true_or,false_or] at hp ha
  rw [ha,hp] at hf
  by_cases he : r=1
  · subst r
    have hi : ((allSlices 1).filter fun U => U⁻¹=U).card≤1 :=
      (card_filter_le ..).trans (by rw [count_slices Nat.zero_lt_one];decide)
    norm_num [necklaces,show Odd (1 : ℕ) by decide] at hf ⊢
    omega
  rw [count_inverse (by omega)] at hf
  rw [necklaces,ite_eq_right he]
  omega

end Turn.Neck

end Directions
