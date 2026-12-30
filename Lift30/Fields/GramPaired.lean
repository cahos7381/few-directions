/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramFourPoint
/-!
# Paired four-point endpoints
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes


theorem pair_description (hu : UnitSet P) (hn : P.card=4) (h : Symmetric P) :
    ∃ x y, x≠y ∧ x≠-y ∧ P={x,-x,y,-y} := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<P.card by omega)
  have hh := h x hx
  have hc : ¬P⊆{x,-x} := by
    intro hs
    have := (card_le_card hs).trans (card_insert_le x {-x})
    rw [card_singleton] at this
    omega
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hy'
  have hi := h y hy
  have h₁ := Ne.symm hy'.1
  have h₂ : x≠-y := fun he => hy'.2 (by rw [he,neg_neg])
  have h₃ : x≠-x := fun he => unit_ne (hu _ hx) (neg_eq_self.mp he.symm)
  have h₄ : y≠-y := fun he => unit_ne (hu _ hy) (neg_eq_self.mp he.symm)
  have hv : ({x,-x,y,-y} : Finset ℂ).card=4 := card_eq_four.mpr
    ⟨_,_,_,_,h₃,h₁,h₂,Ne.symm hy'.2,mt neg_inj.mp h₁,h₄,rfl⟩
  exact ⟨x,y,h₁,h₂,(eq_of_subset_of_card_le
    (show ({x,-x,y,-y} : Finset ℂ)⊆P by
      simp only [insert_subset_iff,singleton_subset_iff];exact ⟨hx,hh,hy,hi⟩)
    (by omega)).symm⟩

private theorem pair_prod (hu : UnitSet P) (hx : x≠y) (hy : x≠-y)
    (he : P={x,-x,y,-y}) :
    products P={x*(-x),y*(-y),x*y,x*(-y)} := by
  have hA : x∈P := by rw [he];simp
  have hB : y∈P := by rw [he];simp
  have hC : -x∈P := by rw [he];simp
  have hD : -y∈P := by rw [he];simp
  have h₃ : x≠-x := fun e => unit_ne (hu _ hA) (neg_eq_self.mp e.symm)
  have h₄ : y≠-y := fun e => unit_ne (hu _ hB) (neg_eq_self.mp e.symm)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := (mem_products hu).mp hz
    rw [he] at ha hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      first | contradiction | simp [mul_comm]
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨included hu hA hC h₃,included hu hB hD h₄,included hu hA hB hx,included hu hA hD hy⟩

theorem four_of_symmetric (hu : UnitSet P) (hn : P.card=4) (h : Symmetric P) :
    (products P).card=4 := by
  obtain ⟨x,y,hx,hy,he⟩ := pair_description hu hn h
  have ha := unit_ne (hu x (by rw [he];simp))
  have hb := unit_ne (hu y (by rw [he];simp))
  rw [pair_prod hu hx hy he]
  refine card_eq_four.mpr ⟨_,_,_,_,?_,?_,?_,?_,?_,?_,rfl⟩
  · rw [mul_neg,mul_neg,ne_eq,neg_inj,←pow_two,←pow_two,sq_eq_sq_iff_eq_or_eq_neg]
    exact not_or.mpr ⟨hx,hy⟩
  · exact fun h => hy (neg_eq_iff_eq_neg.mp (mul_left_cancel₀ ha h))
  · exact fun h => hx (neg_inj.mp (mul_left_cancel₀ ha h))
  · rw [mul_comm y]
    exact fun h => hy (mul_right_cancel₀ hb h).symm
  · exact fun h => hx (mul_right_cancel₀ (neg_ne_zero.mpr hb) h).symm
  exact fun h => hb (neg_eq_self.mp (mul_left_cancel₀ ha h).symm)

end Directions.BandGap.Lift.Drop.Gram
