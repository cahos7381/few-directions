module

public import Lift30.Background.Groups.WeightCircle

/-!
# Obstructions for a host polygon in terms of lost directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Turn Turn.Shapes Turn.Rim Turn.Neck
variable {A : Finset ℂˣ} {P S : Finset ℂ} {F : PlaneMap} {k a b n m N u v w h t : ℕ}

def loss (P : Finset ℂ) := P.card.choose 2-(lines P).card

theorem curve (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card) :
    P.card^2+2≤N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N+1) := by
  obtain ⟨A,hA,hc,hd⟩ := presentation hp hf
  have he : A.Nonempty := card_pos.mp (by omega)
  have hx := bound he (cost_le hp hA)
  rw [lost,hc,hd] at hx
  have := order_limit hp hA
  unfold loss
  omega

theorem strong (hp : 0<N) (hf : FitsOrder P N) (hn : 2≤P.card) :
    P.card^2+2≤N+parityCost N+3*P.card+
      loss P*min (2*(loss P+1)) P.card+2*parityCost N*loss P := by
  obtain ⟨A,hA,hc,hd⟩ := presentation hp hf
  have he : A.Nonempty := card_pos.mp (by omega)
  have hx := general he (cost_le hp hA) (by omega)
  rw [lost,hc,hd, mul_add, mul_comm _ (2*parityCost N)] at hx
  have := order_limit hp hA
  have hy := curve hp hf (by omega)
  rw [show 2*loss P*(loss P+parityCost N+1)=
    loss P*(2*(loss P+1))+2*parityCost N*loss P by ring] at hy
  unfold loss at *
  rcases le_total (2*(P.card.choose 2-(lines P).card+1)) P.card with h|h
  · rw [min_eq_left h]
    omega
  rw [min_eq_right h]
  omega

end Pressure

end Directions
