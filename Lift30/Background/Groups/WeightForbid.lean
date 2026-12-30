module

public import Lift30.Background.Groups.WeightReserve

/-!
# Extra obstruction at equality from pairs external to the reflection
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

theorem external (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card) (hd : 0<loss P)
    (he : P.card^2+2=N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N+1)) :
    loss P+1≤(P.card-(2*loss P+2+parityCost N)).choose 2 := by
  obtain ⟨A,hA,hc,hm⟩ := presentation hp hf
  have hv : lost A=loss P := by rw [lost,hc,hm,loss]
  have ha : Sharp A (parityCost N) N := by rw [Sharp,hc,hv,he]
  have hh := (equality (card_pos.mp (by omega : 0<A.card)) (cost_le hp hA)
    (order_limit hp hA)).mp ha
  have hw := hh.outside (by omega)
  rwa [hc,hv] at hw

theorem strict (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card) (hd : 0<loss P)
    (hs : (P.card-(2*loss P+2+parityCost N)).choose 2≤loss P) :
    P.card^2+2<N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N+1) := by
  refine lt_of_le_of_ne (curve hp hf hn) ?_
  intro he
  have := external hp hf hn hd he
  omega

end Pressure

end Directions
