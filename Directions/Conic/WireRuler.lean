module

public import Directions.Conic.WireStencil

/-!
# Arranging normalized projections along one real parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {F G H D E : ℕ → ℝ} {α β γ δ u₁ u₂ : ℝ}
variable {Q R : ℕ → ℂ} {L J : ℂ → ℝ} {θ : Shade} {side : Bool}


def horizontal (x y : ℂ) := proj (1/(y.re-x.re)) 0

def Measures (x y : ℂ) (β : ℝ) (L : ℂ → ℝ) :=
  (∃ α, L=proj α β) ∧ L y - L x = 1

theorem Measures.interpolate (hl : Measures x y α L) (hj : Measures x y β J)
    (he : y.re≠x.re) (hd : β=δ*α) (z : ℂ) :
    J z=(1-δ)*horizontal x y z+δ*L z := by
  obtain ⟨⟨a,rfl⟩,hl⟩ := hl
  obtain ⟨⟨b,rfl⟩,hj⟩ := hj
  subst β
  unfold horizontal proj at *
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  rw [show (1-δ)*((1/(y.re-x.re))*z.re+0*z.im)=(1-δ)*z.re/(y.re-x.re) by ring,
    add_mul _ (δ * _),div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  linear_combination z.re*hj-δ*z.re*hl

theorem Measures.gaps (hl : Measures x y α L) (hj : Measures x y β J)
    (he : y.re≠x.re) (hd : β=δ*α) (Q : ℕ → ℂ) (i : ℕ) :
    dif (J ∘ Q) i=(1-δ)*dif (horizontal x y ∘ Q) i+δ*dif (L ∘ Q) i := by
  simp only [dif,Function.comp_apply,hl.interpolate hj he hd]
  ring

theorem Measures.right (hl : Measures x y α L) (hj : Measures x y β J)
    (he : y.re≠x.re) (hd : β=δ*α) (Q : ℕ → ℂ) :
    rightSeq (J ∘ Q)=blend (rightSeq (horizontal x y ∘ Q)) (rightSeq (L ∘ Q)) δ :=
  funext fun i => hl.gaps hj he hd Q (96+i)

theorem Measures.left (hl : Measures x y α L) (hj : Measures x y β J)
    (he : y.re≠x.re) (hd : β=δ*α) (Q : ℕ → ℂ) :
    leftSeq (J ∘ Q)=blend (leftSeq (horizontal x y ∘ Q)) (leftSeq (L ∘ Q)) δ :=
  funext fun i => hl.gaps hj he hd Q (96-i)

def RaySide (side : Bool) (α : ℝ) := if side then 0<α else α<0

theorem RaySide.order (ha : RaySide side α) (hb : RaySide side β) :
    (∃ δ, 0<δ ∧ δ≤1 ∧ β=δ*α) ∨ ∃ δ, 0<δ ∧ δ≤1 ∧ α=δ*β := by
  cases side <;> simp only [RaySide,Bool.false_eq_true,ite_false,ite_true] at ha hb
  · rcases le_total α β with h|h
    · exact .inl ⟨β/α,div_pos_of_neg_of_neg hb ha,(div_le_one_of_neg ha).mpr h,
        (div_mul_cancel₀ _ ha.ne).symm⟩
    exact .inr ⟨α/β,div_pos_of_neg_of_neg ha hb,(div_le_one_of_neg hb).mpr h,
      (div_mul_cancel₀ _ hb.ne).symm⟩
  rcases le_total β α with h|h
  · exact .inl ⟨β/α,div_pos hb ha,(div_le_one ha).mpr h,(div_mul_cancel₀ _ ha.ne').symm⟩
  exact .inr ⟨α/β,div_pos ha hb,(div_le_one hb).mpr h,(div_mul_cancel₀ _ hb.ne').symm⟩

end Wiring

end Directions
