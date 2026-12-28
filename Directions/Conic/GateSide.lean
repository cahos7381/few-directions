module

public import Directions.Conic.GateReverse

/-!
# Adjacency is symmetric and antipodal endpoints are obstructed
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


theorem Near.reverse (hu : UnitSet A) (hs : s∈A) (ht : t∈A)
    (h : Near A s t) : Near A t s := by
  obtain ⟨hst,d,hd,h⟩ := h
  refine ⟨hst.symm,-d,neg_ne_zero.mpr hd,?_⟩
  intro z hz ht' hs'
  have he := height_changed (hu _ hs) (hu _ ht) (hu _ hz) hst hs' ht'
  have h₁ := sub_pos.mpr (h z hz hs' ht')
  rw [←mul_sub] at h₁
  have hh := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) he
  rw [pow_two,mul_mul_mul_comm] at hh
  have := neg_of_mul_neg_right hh h₁.le
  linarith

theorem anti_stop (hu : UnitSet A) (hs : s∈A) (ht : -s∈A)
    (hz : z∈A) (hz' : -z∈A) (he : z≠s) (he' : z≠-s) :
    ¬Near A s (-s) := by
  intro h
  have h₂ : height (-s) z=height s (-z) := by rw [height,height,div_neg_eq_neg_div,neg_div]
  have h₃ : height (-s) s=height s (-s) := by rw [height,height,div_neg_eq_neg_div,neg_div]
  obtain ⟨hst,d,hd,h⟩ := h
  have hv := height_changed (hu _ hs) (hu _ ht) (hu _ hz) hst he he'
  rw [h₂,h₃] at hv
  have ha := sub_pos.mpr (h z hz he he')
  have hb := sub_pos.mpr (h (-z) hz' (by rwa [Ne,neg_eq_iff_eq_neg]) (neg_inj.ne.mpr he))
  rw [←mul_sub] at ha hb
  have hh := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hd) hv
  rw [pow_two,mul_mul_mul_comm] at hh
  exact hh.not_ge (mul_pos ha hb).le

theorem tight_iff (hu : UnitSet A) :
    Certificate A 2 ↔
      (∃ s t, Near (products A) s t ∧ Full A s ∧ Next A t) ∨
      (∃ s t, Near (products A) s t ∧ Peak A s ∧ Peak A t) := by
  rw [Certificate.pair]
  constructor
  · rintro ⟨s,t,h,⟨hs,ht⟩|⟨hs,ht⟩|⟨hs,ht⟩⟩
    · exact .inl ⟨s,t,h,hs,ht⟩
    · exact .inl ⟨t,s,h.reverse (prod_unit hu) hs.1 ht.1,ht,hs⟩
    exact .inr ⟨s,t,h,hs,ht⟩
  rintro (⟨s,t,h,hs,ht⟩|⟨s,t,h,hs,ht⟩)
  · exact ⟨_,_,h,.inl ⟨hs,ht⟩⟩
  exact ⟨_,_,h,.inr (.inr ⟨hs,ht⟩)⟩

end Turn.Shapes

end Directions
