module

public import Lift30.Background.Groups.WeightForbid

/-!
# Obstructions to fitting many directions in small regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Pressure

theorem jamison_order_loss (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N) :
    P.card^2+2≤N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N+1) :=
  curve hp hf hn

theorem jamison_order_loss_strict (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (hd : 0<Pressure.loss P)
    (hs : (P.card-(2*Pressure.loss P+2+parityCost N)).choose 2≤Pressure.loss P) :
    P.card^2+2<N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N+1) :=
  strict hp hf hn hd hs

theorem jamison_parallel_capacity (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (ht : 1≤k) (hh : ∀ v∈codes P, (lineEnds P v).card≤2*k) :
    P.card^2+2≤N+parityCost N+3*P.card+2*Pressure.loss P*(k+parityCost N) :=
  capped hp hf hn ht hh

theorem jamison_parallel_necessary (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (ht : 1≤k) (hh : N+parityCost N+3*P.card+2*Pressure.loss P*(k+parityCost N)<P.card^2+2) :
    ∃ v∈codes P, 2*k<(lineEnds P v).card :=
  popular hp hf hn ht hh

theorem jamison_order_equality {A : Finset ℂˣ} (hp : 0<N) (ha : A.Nonempty)
    (hs : coords A⊆roots N) :
    Sharp A (parityCost N) N ↔ Perfect A (parityCost N) N :=
  equality ha (cost_le hp hs) (order_limit hp hs)

theorem jamison_all_distinct_order (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (hm : (lines P).card=P.card.choose 2) :
    P.card^2+2≤N+parityCost N+3*P.card := by
  simpa [Pressure.loss,hm] using curve hp hf hn

end Directions
