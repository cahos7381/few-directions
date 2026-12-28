module

public import Directions.Reduction.BaryProducts

/-!
# The first surviving cubic moment and its translate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Bary

open scoped Classical
open Wiring Jet Polynomial
variable {P S A T : Finset ℂ} {x y z p q a b : ℂ} {t u d : ℝ}
  {n m k i j r : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def Index (P : Finset ℂ) (r : ℕ) := r+deficit P*3 = (slopeSet P).card

theorem index_iff (hp : Regular P) (hn : 0 < P.card) :
    Index P r ↔ r + 2*(lines P).card+3 = 3*P.card := by
  have h := Jet.count hp hn
  unfold Index
  rw [Turn.slope_count hp] at h ⊢
  omega

theorem below (hp : Regular P) (hr : Index P r) (hk : j+S.card < r) :
    mix P S j = 0 := by
  unfold Index at hr
  exact zero_test ((bound hp S j).trans_lt (by omega)) (fun _ ht => on_nodes hp ht S j)

theorem first (hp : Regular P) (hr : Index P r) (hk : j+S.card = r) :
    mix P S j = moment P 3 r := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp at hk;rw [empty,hk]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hk
    rw [next _ ha,below hp hr (S:=S) (j:=j) (by omega),mul_zero,sub_zero,ih (by omega)]

theorem second (hp : Regular P) (hr : Index P r) (hk : j+S.card = r+1) :
    mix P S j = moment P 3 (r+1) - total S * moment P 3 r := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp at hk;rw [empty,hk];simp [total]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hk
    rw [next _ ha,first hp hr (S:=S) (j:=j) (by omega),ih (by omega),
      total,total,sum_insert ha]
    ring

end Bary

end Directions
