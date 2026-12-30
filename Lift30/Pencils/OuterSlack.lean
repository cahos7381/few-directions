/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterHoles
/-!
# Strict fan slack and its unique order-two exception
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


namespace Rows
variable (o : Rows P A M B α β)
include o

theorem budget (he : (products P).card+3≤2*P.card) :
    (products A).card+(products B).card+(A*B).card+3+(A*M).card+(B*M).card
      ≤ 2*A.card+2*B.card+2*M.card := by
  have := o.card
  have := o.fan_card
  have := card_le_card o.fan_sub
  omega

theorem strict_square (he : (products P).card+3≤2*P.card)
    (ha : A.card≤(products A).card) (hb : B.card≤(products B).card)
    (hn : (products A).card+(products B).card+(A*B).card+4≤2*A.card+2*B.card) :
    (P*P).card<2*P.card := by
  obtain ⟨h,e⟩ := end_period o.unA o.unB o.left o.right
  have h₁ := card_le_card (fill_sub e.pos A)
  have h₂ := card_le_card (fill_sub e.pos B)
  have h₃ := e.kneser
  have h₄ := e.le
  have hA : InOrbit A h := e.one_orbit o.unA o.unB o.left (by omega) (by omega)
  have hB : InOrbit B h := e.flip.one_orbit o.unB o.unA o.right (by omega) (by omega)
  have ht := holes_both o.unA o.unB ha hb hA hB e.pos (by omega)
  have hm : ∀ x∈M,x*x∈products M := by
    intro x hx
    have := tip_defect o.unA o.unM o.left hA e.pos hx
    have := tip_defect o.unB o.unM o.right hB e.pos hx
    have := o.budget he
    exact covered_diagonal o.unM hx e.pos (by omega)
  have := o.hole_bound (fun _ hx => image_mono _ (codes_mono o.subM) (hm _ hx))
  omega

theorem dichotomy (he : (products P).card+3≤2*P.card) :
    Tight P A M B α β ∨ (P*P).card<2*P.card ∨
      (A.card=2 ∧ B.card=2 ∧ (A*B).card=2) := by
  have h₁ := o.left_le
  have h₂ := o.right_le
  have h₃ := o.card
  have h₄ := card_le_card o.fan_sub
  have h₅ := o.fan_card
  have h₆ := o.budget he
  by_cases hs : (products A).card+(products B).card+(A*B).card+4≤2*A.card+2*B.card
  · right
    have h₇ := o.cross_le
    have ha := card_pos.mpr o.left
    have hb := card_pos.mpr o.right
    have hp := products_lower o.unA
    have hq := products_lower o.unB
    have hx := small_two o.unA
    have hy := small_two o.unB
    by_cases ht : 3≤A.card ∧ 3≤B.card
    · exact .inl (o.strict_square he (hp ht.1) (hq ht.2) hs)
    right
    omega
  exact .inl ⟨o,(eq_of_subset_of_card_le o.fan_sub (by omega)).symm,by omega,by omega⟩

end Rows

end Directions.BandGap.Lift.Drop.Gram.Three
